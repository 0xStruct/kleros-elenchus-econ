/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Presets

namespace KlerosElenchus

private def ratToJson (r : Rat) : String :=
  s!"\{\"num\": {r.num}, \"den\": {r.den}}"

private def presetToJson (name : String) (cfg : CourtConfig) : String :=
  let safe := isSafeConfig cfg defaultEps defaultPErr
  let safeStress := isSafeConfigWithStress cfg defaultEps defaultPErr defaultPnkStress
  let totF0 := totalTier0Fee cfg
  let f1 := tier1Fee cfg
  let wStake := winnerAppealStake cfg
  let lStake := loserAppealStake cfg
  let sl := slashAmount cfg
  let bribe := perJurorBribeFloor cfg
  let panelBribe := minPanelBribeCost cfg
  String.intercalate "\n" [
    s!"    \"{name}\": \{",
    s!"      \"isSafe\": {safe},",
    s!"      \"isSafeUnderStress\": {safeStress},",
    s!"      \"bounty\": {ratToJson cfg.bounty},",
    s!"      \"proofCost\": {ratToJson cfg.proofCost},",
    s!"      \"solverBond\": {ratToJson cfg.solverBond},",
    s!"      \"jurorStake\": {ratToJson cfg.jurorStake},",
    s!"      \"slashFraction\": {ratToJson cfg.slashFraction},",
    s!"      \"tier0Fee\": {ratToJson cfg.tier0Fee},",
    s!"      \"appealMultiplier\": {ratToJson cfg.appealMultiplier},",
    s!"      \"appealPanelSize\": {cfg.appealPanelSize},",
    s!"      \"winnerAppealMult\": {ratToJson cfg.winnerAppealMult},",
    s!"      \"loserAppealMult\": {ratToJson cfg.loserAppealMult},",
    s!"      \"verifyCost\": {ratToJson cfg.verifyCost},",
    s!"      \"appealProb\": {ratToJson cfg.appealProb},",
    s!"      \"specCatchProb\": {ratToJson cfg.specCatchProb},",
    s!"      \"panelSize\": {cfg.panelSize},",
    s!"      \"derived\": \{",
    s!"        \"totalTier0Fee\": {ratToJson totF0},",
    s!"        \"tier1Fee\": {ratToJson f1},",
    s!"        \"winnerAppealStake\": {ratToJson wStake},",
    s!"        \"loserAppealStake\": {ratToJson lStake},",
    s!"        \"slashAmount\": {ratToJson sl},",
    s!"        \"perJurorBribeFloor\": {ratToJson bribe},",
    s!"        \"minPanelBribeCost\": {ratToJson panelBribe}",
    "      }",
    "    }"
  ]

def renderSafeParamsJson : String :=
  String.intercalate "\n" [
    "{",
    "  \"schemaVersion\": \"0.3.0\",",
    "  \"assumptions\": {",
    s!"    \"tier1ErrorProb\": {ratToJson defaultEps},",
    s!"    \"lazyErrorProb\": {ratToJson defaultPErr},",
    s!"    \"pnkStressFactor\": {ratToJson defaultPnkStress}",
    "  },",
    "  \"presets\": {",
    presetToJson "micro_bounty" microBountyPreset ++ ",",
    presetToJson "standard_audit_bounty" standardAuditPreset ++ ",",
    presetToJson "borderline_case" borderlineCasePreset,
    "  }",
    "}",
    ""
  ]

end KlerosElenchus

open KlerosElenchus in
def main (args : List String) : IO UInt32 := do
  let ok1 := isSafeConfigWithStress microBountyPreset defaultEps defaultPErr defaultPnkStress
  let ok2 := isSafeConfigWithStress standardAuditPreset defaultEps defaultPErr defaultPnkStress
  let ok3 := isSafeConfigWithStress borderlineCasePreset defaultEps defaultPErr defaultPnkStress
  if !ok1 || !ok2 || !ok3 then
    IO.eprintln "ERROR: preset failed isSafeConfigWithStress check!"
    return 1
  if args.contains "--check" then
    let existing ← IO.FS.readFile "safe-params.json"
    if existing != renderSafeParamsJson then
      IO.eprintln "ERROR: safe-params.json is out of date; run `lake exe elenchus-export`."
      return 1
    IO.println "safe-params.json is up to date and verified."
    return 0
  else
    IO.FS.writeFile "safe-params.json" renderSafeParamsJson
    IO.println "Wrote verified safe-params.json."
    return 0
