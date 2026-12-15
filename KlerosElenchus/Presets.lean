/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Parameters

namespace KlerosElenchus

/-- Recommended preset for clear-cut micro-bounties ($500) on Kleros V2 Court #34,
using Court #34's 100% winner / 200% loser appeal stake multipliers (`m_w = 2`, `m_l = 3`). -/
def microBountyPreset : CourtConfig := {
  bounty           := 500
  proofCost        := 50
  solverBond       := 50
  jurorStake       := 2100
  slashFraction    := 1 / 5
  tier0Fee         := 5
  appealMultiplier := 2
  appealPanelSize  := 5
  winnerAppealMult := 2
  loserAppealMult  := 3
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
  appealMultiplier := 2
  appealPanelSize  := 7
  winnerAppealMult := 2
  loserAppealMult  := 3
  verifyCost       := 2
  appealProb       := 4 / 5
  specCatchProb    := 9 / 10
  panelSize        := 5
}

/-- Borderline / lower clear-cutness preset (`q = 60%`, `p_appeal = 60%`):
demonstrates that lower clear-cutness requires higher `jurorStake` ($2,900) and
`solverBond` ($350) to preserve bribery and spec-gap deterrence. -/
def borderlineCasePreset : CourtConfig := {
  bounty           := 500
  proofCost        := 50
  solverBond       := 350
  jurorStake       := 2900
  slashFraction    := 1 / 5
  tier0Fee         := 5
  appealMultiplier := 2
  appealPanelSize  := 5
  winnerAppealMult := 2
  loserAppealMult  := 3
  verifyCost       := 1 / 2
  appealProb       := 3 / 5
  specCatchProb    := 3 / 5
  panelSize        := 5
}

def defaultEps : Rat := 1 / 100
def defaultPErr : Rat := 1 / 2
def defaultPnkStress : Rat := 1 / 2

end KlerosElenchus
