/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Presets

open KlerosElenchus

theorem microBountyPreset_safe :
    isSafeConfigWithStress microBountyPreset defaultEps defaultPErr defaultPnkStress = true := by
  decide +kernel

theorem microBountyPreset_cert :
    SafeConfigCert microBountyPreset defaultEps defaultPErr ∧
      SafeConfigCert (stressConfig microBountyPreset defaultPnkStress) defaultEps defaultPErr :=
  isSafeConfigWithStress_sound microBountyPreset defaultEps defaultPErr defaultPnkStress
    microBountyPreset_safe

theorem standardAuditPreset_safe :
    isSafeConfigWithStress standardAuditPreset defaultEps defaultPErr defaultPnkStress = true := by
  decide +kernel

theorem standardAuditPreset_cert :
    SafeConfigCert standardAuditPreset defaultEps defaultPErr ∧
      SafeConfigCert (stressConfig standardAuditPreset defaultPnkStress) defaultEps defaultPErr :=
  isSafeConfigWithStress_sound standardAuditPreset defaultEps defaultPErr defaultPnkStress
    standardAuditPreset_safe

theorem borderlineCasePreset_safe :
    isSafeConfigWithStress borderlineCasePreset defaultEps defaultPErr defaultPnkStress = true := by
  decide +kernel

theorem borderlineCasePreset_cert :
    SafeConfigCert borderlineCasePreset defaultEps defaultPErr ∧
      SafeConfigCert (stressConfig borderlineCasePreset defaultPnkStress) defaultEps defaultPErr :=
  isSafeConfigWithStress_sound borderlineCasePreset defaultEps defaultPErr defaultPnkStress
    borderlineCasePreset_safe

-- Negative test: `jurorStake = 1500` passes nominal checks, but fails under a 50% PNK crash.
def pnkCrashVulnerableConfig : CourtConfig :=
  { microBountyPreset with jurorStake := 1500 }

theorem pnkCrashVulnerableConfig_rejected :
    isSafeConfigWithStress pnkCrashVulnerableConfig defaultEps defaultPErr defaultPnkStress = false := by
  decide +kernel

-- Negative test: reducing `panelSize` to 3 on `jurorStake = 1500` makes
-- `minPanelBribeCost < bounty` and is rejected by `isSafeConfig`.
def underCollateralizedConfig : CourtConfig :=
  { microBountyPreset with jurorStake := 1500, panelSize := 3 }

theorem underCollateralizedConfig_rejected :
    isSafeConfig underCollateralizedConfig defaultEps defaultPErr = false := by
  decide +kernel

-- Negative test: `solverBond := 0` and `appealMultiplier := 2` on `appealPanelSize := 1`
-- fails spec-gap deterrence (`0.1 * 520 = 52 >= 0.9 * 20 = 18`).
def specGameableConfig : CourtConfig :=
  { microBountyPreset with solverBond := 0, appealPanelSize := 1 }

theorem specGameableConfig_rejected :
    isSafeConfig specGameableConfig defaultEps defaultPErr = false := by
  decide +kernel

-- Negative test: 25% catch rate with high appeal stake (`f_1 = 40`, `K = 5`, `m_l = 3` -> $600 loser stake)
-- yields negative poster appeal EV and is rejected by `AppealRational`.
def posterNegativeEvAppealConfig : CourtConfig :=
  { microBountyPreset with
      specCatchProb := 1 / 4
      solverBond := 1200
      appealMultiplier := 8 }

theorem posterNegativeEvAppealConfig_rejected :
    isSafeConfig posterNegativeEvAppealConfig defaultEps defaultPErr = false := by
  decide +kernel

-- Partial-information check: at belief rho = 1/10 on microBountyPreset,
-- poster's unconditional appeal EV is negative (`0.09 * 550 - 0.91 * 150 = -87`).
theorem micro_partial_belief_negative :
    posterSpecAppealUtility microBountyPreset (1 / 10) = -87 := by
  decide +kernel

def main : IO UInt32 := do
  if !isSafeConfigWithStress microBountyPreset defaultEps defaultPErr defaultPnkStress then
    IO.eprintln "FAIL: microBountyPreset"
    return 1
  if !isSafeConfigWithStress standardAuditPreset defaultEps defaultPErr defaultPnkStress then
    IO.eprintln "FAIL: standardAuditPreset"
    return 1
  if !isSafeConfigWithStress borderlineCasePreset defaultEps defaultPErr defaultPnkStress then
    IO.eprintln "FAIL: borderlineCasePreset"
    return 1
  if isSafeConfigWithStress pnkCrashVulnerableConfig defaultEps defaultPErr defaultPnkStress then
    IO.eprintln "FAIL: pnkCrashVulnerableConfig should be rejected under stress"
    return 1
  if isSafeConfig underCollateralizedConfig defaultEps defaultPErr then
    IO.eprintln "FAIL: underCollateralizedConfig should be rejected"
    return 1
  if isSafeConfig specGameableConfig defaultEps defaultPErr then
    IO.eprintln "FAIL: specGameableConfig should be rejected"
    return 1
  if isSafeConfig posterNegativeEvAppealConfig defaultEps defaultPErr then
    IO.eprintln "FAIL: posterNegativeEvAppealConfig should be rejected"
    return 1
  IO.println "All KlerosElenchus tests passed."
  return 0
