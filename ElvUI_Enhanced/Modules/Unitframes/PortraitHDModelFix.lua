local E, L, V, P, G = unpack(ElvUI)
local UFPM = E:NewModule("Enhanced_PortraitHDModelFix", "AceHook-3.0", "AceEvent-3.0")
local UF = E:GetModule("UnitFrames")

local _G = _G
local ipairs, next, pairs, tostring, type = ipairs, next, pairs, tostring, type
local find, format, gsub, lower, match, split = string.find, string.format, string.gsub, string.lower, string.match, string.split
local tinsert, twipe = table.insert, table.wipe

local CreateFrame = CreateFrame
local GetTime = GetTime
local hooksecurefunc = hooksecurefunc
local UnitExists = UnitExists
local UnitGUID = UnitGUID
local UnitIsConnected = UnitIsConnected
local UnitIsPlayer = UnitIsPlayer
local UnitIsUnit = UnitIsUnit
local UnitIsVisible = UnitIsVisible
local UnitRace = UnitRace
local UnitSex = UnitSex

-- World-space camera offsets calibrated from HD character M2 head attachments and Cam1 sightlines.
-- Engine notes for WoW 3.3.5a (verified against Wow.exe CGModelFrame / CGPlayerModel):
-- 1. Calling Lua SetCamera(0) or SetCamera(1) binds a live bone-attached M2Camera ([+0x2A4]), locking out SetPosition/SetFacing,
--    while SetCamera(2) sets camera index -1 and fails to render character meshes.
-- 2. On a clean PlayerModel where Lua SetCamera is never called, CGPlayerModel::OnModelLoaded (0x005977C0 -> 0x005974A0)
--    automatically snapshots Cam1 into a detached static world-space CCamera (0x004BFCE0) using the frame's current m_pos
--    ([+0x31C..0x324]) WITHOUT zeroing m_pos first, and ClearModel() does not reset m_pos either.
-- 3. Therefore, m_pos MUST be zeroed via SetPosition(0, 0, 0) and SetFacing(0) immediately before every ClearModel() + SetUnit(unit),
--    and atomic zero-origin rebakes must run once async equipment M2 attachments finish loading so Cam1 is always frozen at (0, 0, 0).
-- 4. CGModelFrame::UpdateTransform (0x0095FBD6) already multiplies both m_pos and m_modelScale (including Cam1)
--    by the frame's effectiveScale, so SetPosition coordinates operate directly in unscaled M2 model-space meters.
local MODEL_CAMERA_PRESETS = {
	["humanmale.m2"] = {x = 2.700, z = -1.070, camX = 3.660},
	["humanfemale.m2"] = {x = 2.062, z = -0.958, camX = 3.000},
	["scourgemale.m2"] = {x = 2.275, z = -0.869, camX = 3.460},
	["scourgefemale.m2"] = {x = 3.962, z = -0.826, camX = 4.620},
	["dwarfmale.m2"] = {x = 3.550, z = -0.726, camX = 4.280},
	["dwarffemale.m2"] = {x = 1.762, z = -0.522, camX = 2.670},
	["nightelfmale.m2"] = {x = 4.300, z = -1.286, camX = 5.030},
	["nightelffemale.m2"] = {x = 4.038, z = -1.135, camX = 4.790},
	["gnomemale.m2"] = {x = 1.575, z = -0.204, camX = 2.490},
	["gnomefemale.m2"] = {x = 1.225, z = -0.179, camX = 2.160},
	["draeneimale.m2"] = {x = 4.338, z = -1.139, camX = 5.470},
	["draeneifemale.m2"] = {x = 3.663, z = -1.261, camX = 4.530},
	["orcmale.m2"] = {x = 2.913, z = -0.860, camX = 4.210},
	["orcfemale.m2"] = {x = 2.850, z = -0.863, camX = 3.660},
	["taurenmale.m2"] = {x = 4.013, z = -0.634, camX = 5.410},
	["taurenfemale.m2"] = {x = 2.587, z = -0.550, camX = 3.960},
	["trollmale.m2"] = {x = 3.587, z = -0.758, camX = 5.030},
	["trollfemale.m2"] = {x = 3.700, z = -0.979, camX = 4.450},
	["bloodelfmale.m2"] = {x = 3.688, z = -1.204, camX = 4.400},
	["bloodelffemale.m2"] = {x = 2.538, z = -0.924, camX = 3.550},
}

local REBAKE_DELAYS = {0.08, 0.25, 0.60, 1.25}

local unitTypes = {
	{"player", "target", "targettarget", "targettargettarget", "focus", "focustarget", "pet", "pettarget"},
	{"party", "raid", "raid40"},
	{"boss", "arena"},
}

local pendingPortraits = {}
local retryFrame = CreateFrame("Frame")
retryFrame:Hide()

local portraitHDModelFix

local function getOUF()
	return E.oUF or _G.ElvUF
end

local function getUnitRaceModelKey(unit)
	if not unit or not UnitIsPlayer(unit) then return nil end
	local _, raceFile = UnitRace(unit)
	local sex = UnitSex(unit)
	if not raceFile or (sex ~= 2 and sex ~= 3) then return nil end
	return lower(raceFile) .. (sex == 2 and "male.m2" or "female.m2")
end

local function resolvePresetFromModelString(modelLower)
	local modelFile = match(modelLower, "([^\\/]+)$") or modelLower
	return MODEL_CAMERA_PRESETS[modelFile] or MODEL_CAMERA_PRESETS[gsub(modelFile, "npc%.m2$", ".m2")]
end

local function getPortraitTargetAlpha(frame)
	local db = frame and frame.db
	local portraitDB = db and db.portrait
	if portraitDB and portraitDB.enable and frame.USE_PORTRAIT_OVERLAY then
		return portraitDB.overlayAlpha or 0.35
	end
	return 1
end

local function setModelAlpha(model, frame, alpha)
	if frame and frame.USE_PORTRAIT_OVERLAY and alpha > 0 then
		model:SetAlpha(0)
	end
	model:SetAlpha(alpha)
end

local function updateCachedTransform(portrait)
	local customModel = portrait and portrait.hdCustomModel
	if not customModel or not customModel.preset then return end

	local cfg = E.db.enhanced.unitframe.portraitHDModelFix
	local preset = customModel.preset
	local posX = preset.x + (cfg.zoom or 0)
	if preset.camX and posX > preset.camX - 0.35 then
		posX = preset.camX - 0.35
	end
	local posY = (preset.y or 0) + (cfg.xOffset or 0)
	local posZ = preset.z + (cfg.yOffset or 0)

	local rotation = cfg.rotation
	if rotation == nil then
		rotation = 0.5
	end

	if cfg.mirrorTarget then
		local frame = portrait.__owner or portrait:GetParent()
		local ufType = frame and frame.unitframeType
		if ufType and ufType ~= "player" and ufType ~= "pet" and ufType ~= "party" and ufType ~= "raid" and ufType ~= "raid40" then
			rotation = -rotation
		end
	end

	customModel.cachedPosX = posX
	customModel.cachedPosY = posY
	customModel.cachedPosZ = posZ
	customModel.cachedRotation = rotation

	if customModel:IsVisible() and not customModel.pendingVisibleLoad then
		customModel:SetPosition(posX, posY, posZ)
		customModel:SetFacing(rotation)
	end
end

local function hideCustomModel(portrait, restoreAlpha)
	local customModel = portrait and portrait.hdCustomModel
	if customModel then
		customModel.preset = nil
		customModel.guid = nil
		customModel.modelPath = nil
		customModel.meshVerified = nil
		customModel.forceReload = nil
		customModel.pendingVisibleLoad = nil
		customModel.awaitingPortraitBake = nil
		customModel.rebakeStep = nil
		customModel.rebakeElapsed = nil
		customModel.alphaSyncRemaining = nil
		customModel:SetPosition(0, 0, 0)
		customModel:SetFacing(0)
		customModel:Hide()
	end

	if restoreAlpha and portrait then
		local frame = portrait.__owner or portrait:GetParent()
		setModelAlpha(portrait, frame, getPortraitTargetAlpha(frame))
	end
end

local function armAsyncSyncWindow(customModel)
	customModel.meshVerified = nil
	customModel.awaitingPortraitBake = true
	customModel.rebakeStep = 1
	customModel.rebakeElapsed = 0
	customModel.alphaSyncRemaining = 2
	customModel.alphaTick = 0
end

local function performAtomicUnitLoad(customModel, unit, ownerFrame, ownerPortrait)
	customModel.updating = true
	customModel:SetPosition(0, 0, 0)
	customModel:SetFacing(0)
	customModel:ClearModel()
	customModel:SetUnit(unit)
	setModelAlpha(customModel, ownerFrame, getPortraitTargetAlpha(ownerFrame))
	updateCachedTransform(ownerPortrait)
	customModel.updating = nil
end

-- Runs only while customModel is visible on screen (WoW skips OnUpdate automatically on hidden frames).
local function customModelOnUpdate(m, elapsed)
	local ownerPortrait = m.ownerPortrait
	if not ownerPortrait or not m.preset or not E.db.enhanced.unitframe.portraitHDModelFix.enable then
		m:SetPosition(0, 0, 0)
		m:SetFacing(0)
		m:Hide()
		return
	end

	if ownerPortrait:GetAlpha() > 0 then
		ownerPortrait:SetAlpha(0)
	end

	local ownerFrame = ownerPortrait.__owner or ownerPortrait:GetParent()
	local unit = ownerFrame and ownerFrame.unit

	if m.pendingVisibleLoad then
		if not m:IsVisible() then
			return
		end
		m.pendingVisibleLoad = nil
		if unit and UnitExists(unit) and UnitIsConnected(unit) and UnitIsVisible(unit) then
			m.guid = UnitGUID(unit)
			armAsyncSyncWindow(m)
			performAtomicUnitLoad(m, unit, ownerFrame, ownerPortrait)
		else
			hideCustomModel(ownerPortrait, true)
			return
		end
	end

	if not m.meshVerified then
		local loaded = m:GetModel()
		if type(loaded) == "string" and loaded ~= "" then
			local loadedLower = lower(loaded)
			local actualPreset = resolvePresetFromModelString(loadedLower)
			if not actualPreset then
				-- Unit shapeshifted or polymorphed into a non-character creature model
				hideCustomModel(ownerPortrait, true)
				return
			end

			m.meshVerified = true
			m.modelPath = loadedLower
			if m.preset ~= actualPreset then
				m.preset = actualPreset
				updateCachedTransform(ownerPortrait)
			end

			setModelAlpha(m, ownerFrame, getPortraitTargetAlpha(ownerFrame))
		end
	end

	local dt = elapsed or 0.016

	if m.rebakeStep then
		m.rebakeElapsed = (m.rebakeElapsed or 0) + dt
		local targetDelay = REBAKE_DELAYS[m.rebakeStep]
		if not targetDelay then
			m.rebakeStep = nil
		elseif m.rebakeElapsed >= targetDelay then
			m.rebakeStep = m.rebakeStep + 1
			if not REBAKE_DELAYS[m.rebakeStep] then
				m.rebakeStep = nil
			end
			if unit and UnitExists(unit) and UnitIsConnected(unit) and UnitIsVisible(unit) then
				performAtomicUnitLoad(m, unit, ownerFrame, ownerPortrait)
			end
		end
	end

	if m.alphaSyncRemaining and m.alphaSyncRemaining > 0 then
		m.alphaSyncRemaining = m.alphaSyncRemaining - dt
		m.alphaTick = (m.alphaTick or 0) + dt
		if m.alphaTick >= 0.1 then
			m.alphaTick = 0
			setModelAlpha(m, ownerFrame, getPortraitTargetAlpha(ownerFrame))
		end
	end

	if m.cachedPosX and not m.pendingVisibleLoad then
		m:SetPosition(m.cachedPosX, m.cachedPosY, m.cachedPosZ)
		m:SetFacing(m.cachedRotation)
	end
end

local function getOrCreateCustomModel(portrait, frame)
	local customModel = portrait.hdCustomModel
	if not customModel then
		customModel = CreateFrame("PlayerModel", nil, portrait:GetParent() or frame)
		customModel:Hide()
		customModel:EnableMouse(false)
		customModel:EnableMouseWheel(false)
		customModel.ownerPortrait = portrait

		customModel:SetScript("OnUpdate", customModelOnUpdate)

		customModel:SetScript("OnSizeChanged", function(m)
			if m.ownerPortrait and m.preset then
				updateCachedTransform(m.ownerPortrait)
			end
		end)

		customModel:SetScript("OnHide", function(m)
			m.guid = nil
			m.modelPath = nil
			m.meshVerified = nil
			m.pendingVisibleLoad = nil
			m.rebakeStep = nil
			m:SetPosition(0, 0, 0)
			m:SetFacing(0)
		end)

		customModel:SetScript("OnShow", function(m)
			if m.updating or not m.preset then return end
			if not E.db.enhanced.unitframe.portraitHDModelFix.enable then
				m:SetPosition(0, 0, 0)
				m:SetFacing(0)
				m:Hide()
				return
			end

			local ownerPortrait = m.ownerPortrait
			local ownerFrame = ownerPortrait and (ownerPortrait.__owner or ownerPortrait:GetParent())
			local unit = ownerFrame and ownerFrame.unit
			if unit and UnitExists(unit) and UnitIsConnected(unit) and UnitIsVisible(unit) and m:IsVisible() then
				m.pendingVisibleLoad = nil
				m.guid = UnitGUID(unit)
				armAsyncSyncWindow(m)
				performAtomicUnitLoad(m, unit, ownerFrame, ownerPortrait)
			else
				m:SetPosition(0, 0, 0)
				m:SetFacing(0)
				m.pendingVisibleLoad = true
			end
		end)

		portrait.hdCustomModel = customModel
	end

	local parent = portrait:GetParent() or frame
	if parent and customModel:GetParent() ~= parent then
		customModel:SetParent(parent)
	end

	if customModel.anchoredTo ~= portrait then
		customModel:ClearAllPoints()
		customModel:SetAllPoints(portrait)
		customModel.anchoredTo = portrait
	end

	customModel:SetFrameStrata(portrait:GetFrameStrata())
	customModel:SetFrameLevel(portrait:GetFrameLevel())

	return customModel
end

local function queuePortraitRetry(portrait, waitVisible, duration)
	local existing = pendingPortraits[portrait]
	local deadline = GetTime() + (duration or 5)
	if not existing then
		pendingPortraits[portrait] = {waitVisible = waitVisible, deadline = deadline}
	else
		existing.waitVisible = waitVisible
		if deadline > existing.deadline then
			existing.deadline = deadline
		end
	end
	retryFrame:Show()
end

local function onPortraitHide(portrait)
	pendingPortraits[portrait] = nil
	hideCustomModel(portrait, false)
end

local function onPortraitShow(portrait)
	if E.db.enhanced.unitframe.portraitHDModelFix.enable then
		portraitHDModelFix(portrait)
	end
end

retryFrame:SetScript("OnUpdate", function(self)
	if not E.db.enhanced.unitframe.portraitHDModelFix.enable then
		twipe(pendingPortraits)
		self:Hide()
		return
	end

	local now = GetTime()
	local batch = {}
	local forceBatch = {}

	for portrait, entry in pairs(pendingPortraits) do
		local frame = portrait.__owner or portrait:GetParent()
		local unit = frame and frame.unit
		if entry.waitVisible then
			if unit and UnitExists(unit) and UnitIsConnected(unit) and UnitIsVisible(unit) then
				pendingPortraits[portrait] = nil
				forceBatch[#forceBatch + 1] = portrait
			elseif now >= entry.deadline then
				pendingPortraits[portrait] = nil
			end
		else
			local rawModel = portrait:GetModel()
			if (type(rawModel) == "string" and rawModel ~= "") or now >= entry.deadline then
				pendingPortraits[portrait] = nil
				batch[#batch + 1] = portrait
			end
		end
	end

	for i = 1, #forceBatch do
		local portrait = forceBatch[i]
		if portrait.__owner and portrait.ForceUpdate then
			portrait:ForceUpdate()
		else
			portraitHDModelFix(portrait)
		end
	end

	for i = 1, #batch do
		portraitHDModelFix(batch[i])
	end

	if not next(pendingPortraits) then
		self:Hide()
	end
end)

portraitHDModelFix = function(self, unit)
	if not self or not self:IsObjectType("Model") then return end

	local cfg = E.db.enhanced.unitframe.portraitHDModelFix
	if not cfg.enable then
		pendingPortraits[self] = nil
		hideCustomModel(self, false)
		return
	end

	local frame = self.__owner or self:GetParent()
	if not frame or not frame.USE_PORTRAIT or (frame.db and frame.db.portrait and frame.db.portrait.style ~= "3D") or not self:IsShown() then
		pendingPortraits[self] = nil
		hideCustomModel(self, false)
		return
	end

	unit = unit or frame.unit
	local targetAlpha = getPortraitTargetAlpha(frame)
	if not unit or not UnitExists(unit) or not UnitIsConnected(unit) then
		pendingPortraits[self] = nil
		hideCustomModel(self, true)
		return
	end

	if not UnitIsVisible(unit) then
		if unit == "player" then
			queuePortraitRetry(self, true, 5)
		else
			pendingPortraits[self] = nil
		end
		hideCustomModel(self, true)
		return
	end

	local guid = UnitGUID(unit)
	local rawModel = (not self.guid or self.guid == guid) and self:GetModel() or nil
	local hasLoadedModel = type(rawModel) == "string" and rawModel ~= ""
	local modelLower = hasLoadedModel and lower(rawModel) or nil

	if hasLoadedModel then
		pendingPortraits[self] = nil
		if cfg.debug and (not frame.__eventless or self.hdLastDebugModel ~= rawModel) then
			self.hdLastDebugModel = rawModel
			E:Print(format("|cffc79c6eUnit:|r %s; |cffc79c6eModel:|r %s", frame.unitframeType or tostring(unit), gsub(rawModel, ".+\\(%S+%.m2)", "%1")))
		end
	end

	if cfg.mode ~= "LEGACY" then
		local preset
		if modelLower then
			preset = resolvePresetFromModelString(modelLower)
		else
			local raceKey = getUnitRaceModelKey(unit)
			if raceKey then
				preset = MODEL_CAMERA_PRESETS[raceKey]
			end
		end

		if preset then
			pendingPortraits[self] = nil
			local customModel = getOrCreateCustomModel(self, frame)
			local needsReload = customModel.forceReload
				or not customModel:IsShown()
				or customModel.guid ~= guid
				or type(customModel:GetModel()) ~= "string"
				or (modelLower and customModel.modelPath and customModel.modelPath ~= modelLower)

			customModel.updating = true
			customModel.forceReload = nil
			customModel.preset = preset
			self:SetAlpha(0)
			customModel:Show()
			customModel.updating = nil

			if needsReload then
				customModel.guid = guid
				customModel.modelPath = modelLower
				if customModel:IsVisible() then
					customModel.pendingVisibleLoad = nil
					armAsyncSyncWindow(customModel)
					performAtomicUnitLoad(customModel, unit, frame, self)
				else
					customModel:SetPosition(0, 0, 0)
					customModel:SetFacing(0)
					customModel.pendingVisibleLoad = true
					updateCachedTransform(self)
				end
			elseif customModel.awaitingPortraitBake and customModel:IsVisible() and not frame.__eventless then
				-- UNIT_PORTRAIT_UPDATE arrived after async equipment/texture composite completed
				customModel.awaitingPortraitBake = nil
				performAtomicUnitLoad(customModel, unit, frame, self)
			else
				setModelAlpha(customModel, frame, targetAlpha)
				updateCachedTransform(self)
			end
			return
		elseif not hasLoadedModel then
			-- Non-player unit (e.g. humanoid NPC trainer/guard) whose M2 is still loading
			queuePortraitRetry(self, false, 5)
			hideCustomModel(self, true)
			return
		end
	elseif not hasLoadedModel then
		queuePortraitRetry(self, false, 5)
		hideCustomModel(self, true)
		return
	end

	hideCustomModel(self, true)

	if modelLower then
		for _, modelName in ipairs(UFPM.modelsToFix) do
			if find(modelLower, modelName, 1, true) then
				self:SetCamera(1)
				break
			end
		end
	end
end

function UFPM:HookPortrait(portrait)
	if not portrait or not portrait:IsObjectType("PlayerModel") then return end

	self.hookedPortraits[portrait] = true

	if portrait.PostUpdate and not self:IsHooked(portrait, "PostUpdate") then
		self:SecureHook(portrait, "PostUpdate", portraitHDModelFix)
	end

	if not portrait.hdScriptsHooked then
		portrait:HookScript("OnHide", onPortraitHide)
		portrait:HookScript("OnShow", onPortraitShow)
		hooksecurefunc(portrait, "SetAlpha", function(p, alpha)
			if alpha and alpha > 0 and p.hdCustomModel and p.hdCustomModel:IsShown() then
				p:SetAlpha(0)
			end
		end)
		portrait.hdScriptsHooked = true
	end
end

function UFPM:HookAllPortraits()
	local oUF = getOUF()
	if oUF and oUF.objects then
		for _, frame in ipairs(oUF.objects) do
			if frame.Portrait3D then
				self:HookPortrait(frame.Portrait3D)
			end
		end
	end

	for i = 1, #unitTypes do
		for _, unit in ipairs(unitTypes[i]) do
			local frame = _G["ElvUF_" .. E:StringTitle(unit)]
			if frame and frame.Portrait3D then
				self:HookPortrait(frame.Portrait3D)
			end
		end
	end
end

function UFPM:RefreshPortraits()
	if not E.db.enhanced.unitframe.portraitHDModelFix.enable then return end

	for portrait in pairs(self.hookedPortraits) do
		if portrait.hdCustomModel and portrait.hdCustomModel:IsShown() and portrait.hdCustomModel.preset then
			local frame = portrait.__owner or portrait:GetParent()
			setModelAlpha(portrait.hdCustomModel, frame, getPortraitTargetAlpha(frame))
			updateCachedTransform(portrait)
		elseif portrait:IsShown() then
			portraitHDModelFix(portrait)
		end
	end
end

function UFPM:RebuildModelList()
	twipe(self.modelsToFix)
	local modelList = gsub(E.db.enhanced.unitframe.portraitHDModelFix.modelsToFix or "", "%s+", "")

	if modelList ~= "" then
		for _, modelName in ipairs({split(";", modelList)}) do
			if modelName ~= "" then
				tinsert(self.modelsToFix, lower(modelName))
			end
		end
	end
end

function UFPM:UpdatePortraits()
	self:RebuildModelList()
	self:HookAllPortraits()

	local oUF = getOUF()
	if oUF and oUF.objects then
		for _, frame in ipairs(oUF.objects) do
			local portrait = frame.Portrait3D
			if portrait then
				if frame.USE_PORTRAIT and frame.Portrait == portrait and frame.unit and frame:IsShown() then
					if portrait.__owner and portrait.ForceUpdate then
						portrait:ForceUpdate()
					else
						portraitHDModelFix(portrait, frame.unit)
					end
				else
					hideCustomModel(portrait, false)
				end
			end
		end
	end
end

function UFPM:PLAYER_ENTERING_WORLD()
	if E.db.enhanced.unitframe.portraitHDModelFix.enable then
		self:UpdatePortraits()
	end
end

function UFPM:UNIT_MODEL_CHANGED(_, eventUnit)
	if not eventUnit or not E.db.enhanced.unitframe.portraitHDModelFix.enable then return end

	for portrait in pairs(self.hookedPortraits) do
		local frame = portrait.__owner or portrait:GetParent()
		local unit = frame and frame.unit
		if unit and portrait:IsShown() and UnitExists(unit) and UnitIsUnit(unit, eventUnit) then
			if portrait.hdCustomModel then
				portrait.hdCustomModel.forceReload = true
			end
			portraitHDModelFix(portrait, unit)
		end
	end
end

local function onConfigurePortrait(_, frame)
	if not frame or not frame.Portrait3D then return end

	UFPM:HookPortrait(frame.Portrait3D)

	if frame.USE_PORTRAIT and frame.db and frame.db.portrait and frame.db.portrait.style == "3D" and frame.Portrait3D:IsShown() then
		portraitHDModelFix(frame.Portrait3D, frame.unit)
	else
		hideCustomModel(frame.Portrait3D, false)
	end
end

function UFPM:ToggleState()
	if E.db.enhanced.unitframe.portraitHDModelFix.enable then
		if not self.hooked then
			self:SecureHook(UF, "PortraitUpdate", portraitHDModelFix)
			self:SecureHook(UF, "Configure_Portrait", onConfigurePortrait)
			self:RegisterEvent("PLAYER_ENTERING_WORLD")
			self:RegisterEvent("UNIT_MODEL_CHANGED")
			self.hooked = true
		end

		self:HookAllPortraits()
		self:UpdatePortraits()
	else
		twipe(pendingPortraits)
		retryFrame:Hide()
		self:UnregisterEvent("PLAYER_ENTERING_WORLD")
		self:UnregisterEvent("UNIT_MODEL_CHANGED")

		for portrait in pairs(self.hookedPortraits) do
			hideCustomModel(portrait, true)
		end

		if self.hooked then
			self:UnhookAll()
			self.hooked = nil
		end

		self:UpdatePortraits()
	end
end

function UFPM:Initialize()
	if not E.private.unitframe.enable then return end

	self.modelsToFix = {}
	self.hookedPortraits = {}

	local cfg = E.db.enhanced.unitframe.portraitHDModelFix
	if not cfg.v2Calibrated then
		cfg.zoom = 0
		cfg.xOffset = 0
		cfg.yOffset = 0
		cfg.v2Calibrated = true
	end

	if not cfg.enable then return end

	self:ToggleState()
end

local function InitializeCallback()
	UFPM:Initialize()
end

E:RegisterModule(UFPM:GetName(), InitializeCallback)
