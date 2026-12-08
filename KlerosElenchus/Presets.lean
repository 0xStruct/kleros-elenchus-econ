/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Parameters

namespace KlerosElenchus

/-- Recommended preset for micro-bounties ($500) on Kleros V2 Court #34. -/
def microBountyPreset : CourtConfig := {
  bounty           := 500
  proofCost        := 50
  solverBond       := 50
  jurorStake       := 2100
  slashFraction    := 1 / 5
  tier0Fee         := 5
  appealMultiplier := 20
  verifyCost       := 1 / 2
  appealProb       := 4 / 5
  specCatchProb    := 9 / 10
  panelSize        := 5
}

/-- Recommended preset for standard formal-verification / audit bounties ($5,000). -/
def standardAuditPreset : CourtConfig := {
  bounty           := 5000
  proofCost        := 500
  solverBond       := 500
  jurorStake       := 8500
  slashFraction    := 1 / 2
  tier0Fee         := 25
  appealMultiplier := 40
  verifyCost       := 2
  appealProb       := 4 / 5
  specCatchProb    := 9 / 10
  panelSize        := 5
}

def defaultEps : Rat := 1 / 100
def defaultPErr : Rat := 1 / 2
def defaultPnkStress : Rat := 1 / 2

end KlerosElenchus
