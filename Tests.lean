/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Presets

open KlerosElenchus

-- Machine-checked proofs that both exported presets satisfy `isSafeConfig`
-- and therefore carry a full `SafeConfigCert`.
theorem microBountyPreset_safe :
    isSafeConfig microBountyPreset defaultEps defaultPErr = true := by
  decide +kernel

theorem microBountyPreset_cert :
    SafeConfigCert microBountyPreset defaultEps defaultPErr :=
  isSafeConfig_sound microBountyPreset defaultEps defaultPErr microBountyPreset_safe

theorem standardAuditPreset_safe :
    isSafeConfig standardAuditPreset defaultEps defaultPErr = true := by
  decide +kernel

theorem standardAuditPreset_cert :
    SafeConfigCert standardAuditPreset defaultEps defaultPErr :=
  isSafeConfig_sound standardAuditPreset defaultEps defaultPErr standardAuditPreset_safe

-- Negative test: reducing `panelSize` to 3 on `microBountyPreset` makes
-- `minPanelBribeCost < bounty` and is rejected by `isSafeConfig`.
def underCollateralizedConfig : CourtConfig :=
  { microBountyPreset with panelSize := 3 }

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
  IO.println "All KlerosElenchus tests passed."
  return 0
