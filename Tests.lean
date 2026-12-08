/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Presets

open KlerosElenchus

-- Machine-checked proofs that both exported presets satisfy `isSafeConfig`
-- and therefore carry a full `SafeConfigCert`.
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

-- Negative test: `jurorStake = 1500` passes nominal checks, but fails under a 50% PNK crash.
def pnkCrashVulnerableConfig : CourtConfig :=
  { microBountyPreset with jurorStake := 1500 }

theorem pnkCrashVulnerableConfig_rejected :
    isSafeConfigWithStress pnkCrashVulnerableConfig defaultEps defaultPErr defaultPnkStress = false := by
  decide +kernel

-- Negative test: reducing `panelSize` to 3 on `microBountyPreset` makes
-- `minPanelBribeCost < bounty` and is rejected by `isSafeConfig`.
def underCollateralizedConfig : CourtConfig :=
  { microBountyPreset with jurorStake := 1500, panelSize := 3 }

theorem underCollateralizedConfig_rejected :
    isSafeConfig underCollateralizedConfig defaultEps defaultPErr = false := by
  decide +kernel

-- Negative test: setting `solverBond := 0` and `appealMultiplier := 2` (`tier1Fee = 10`)
-- fails spec-gap deterrence (`50 >= 9/10 * 10 = 9`) and is rejected.
def specGameableConfig : CourtConfig :=
  { microBountyPreset with solverBond := 0, appealMultiplier := 2 }

theorem specGameableConfig_rejected :
    isSafeConfig specGameableConfig defaultEps defaultPErr = false := by
  decide +kernel

-- Negative test: setting `appealMultiplier := 120` (`tier1Fee = 600 > bounty = 500`)
-- violates `AppealRational` (`tier1Fee < bounty`) and is rejected.
def appealTooExpensiveConfig : CourtConfig :=
  { microBountyPreset with appealMultiplier := 120 }

theorem appealTooExpensiveConfig_rejected :
    isSafeConfig appealTooExpensiveConfig defaultEps defaultPErr = false := by
  decide +kernel

-- Negative test (Finding 2): 25% catch rate, $1,200 solver bond, $400 appeal fee
-- has `tier1Fee < bounty` (400 < 500), yet poster's appeal EV is -$175 < 0.
def posterNegativeEvAppealConfig : CourtConfig :=
  { microBountyPreset with
      specCatchProb := 1 / 4
      solverBond := 1200
      appealMultiplier := 80 }

theorem posterNegativeEvAppealConfig_rejected :
    isSafeConfig posterNegativeEvAppealConfig defaultEps defaultPErr = false := by
  decide +kernel

-- Negative test (Finding 3): $900 bounty, $0 solver bond, 100% stress hits exact
-- tie 90 = 90 on spec-gap deterrence and must be rejected.
def boundaryTieConfig : CourtConfig :=
  { microBountyPreset with bounty := 900, proofCost := 90, solverBond := 0 }

theorem boundaryTieConfig_rejected :
    isSafeConfigWithStress boundaryTieConfig defaultEps defaultPErr 1 = false := by
  decide +kernel

def main : IO UInt32 := do
  if !isSafeConfig microBountyPreset defaultEps defaultPErr then
    IO.eprintln "FAIL: microBountyPreset"
    return 1
  if !isSafeConfig standardAuditPreset defaultEps defaultPErr then
    IO.eprintln "FAIL: standardAuditPreset"
    return 1
  if isSafeConfig underCollateralizedConfig defaultEps defaultPErr then
    IO.eprintln "FAIL: underCollateralizedConfig should be rejected"
    return 1
  if isSafeConfig specGameableConfig defaultEps defaultPErr then
    IO.eprintln "FAIL: specGameableConfig should be rejected"
    return 1
  if isSafeConfigWithStress pnkCrashVulnerableConfig defaultEps defaultPErr defaultPnkStress then
    IO.eprintln "FAIL: pnkCrashVulnerableConfig should be rejected under stress"
    return 1
  if isSafeConfig appealTooExpensiveConfig defaultEps defaultPErr then
    IO.eprintln "FAIL: appealTooExpensiveConfig should be rejected"
    return 1
  if isSafeConfig posterNegativeEvAppealConfig defaultEps defaultPErr then
    IO.eprintln "FAIL: posterNegativeEvAppealConfig should be rejected"
    return 1
  if isSafeConfigWithStress boundaryTieConfig defaultEps defaultPErr 1 then
    IO.eprintln "FAIL: boundaryTieConfig should be rejected"
    return 1
  IO.println "All KlerosElenchus tests passed."
  return 0
