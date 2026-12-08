/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Basic

namespace KlerosElenchus

/-- Tier-1 human appeal fee `f_1 = beta * f_0`. -/
def tier1Fee (cfg : CourtConfig) : Rat :=
  cfg.appealMultiplier * cfg.tier0Fee

/-- Total Tier-0 arbitration fee charged up front across all `panelSize` jurors. -/
def totalTier0Fee (cfg : CourtConfig) : Rat :=
  ((cfg.panelSize : Int) : Rat) * cfg.tier0Fee

/-- Stake slashed from an incoherent Tier-0 juror `alpha * s`. -/
def slashAmount (cfg : CourtConfig) : Rat :=
  cfg.slashFraction * cfg.jurorStake

theorem tier1Fee_pos (cfg : CourtConfig) (h : ValidConfig cfg) : 0 < tier1Fee cfg := by
  unfold tier1Fee
  exact Rat.mul_pos (Trans.trans (by decide : (0 : Rat) < 1) h.appealMult_gt_one) h.tier0Fee_pos

theorem slashAmount_pos (cfg : CourtConfig) (h : ValidConfig cfg) : 0 < slashAmount cfg := by
  unfold slashAmount
  exact Rat.mul_pos h.slash_pos h.jurorStake_pos

/-- Expected utility of an honest Tier-0 juror who runs the Lean 4 verifier (`verifyCost`).
When all jurors verify honestly, the Tier-0 ruling is accurate, no appeal overturns it,
and the juror earns `tier0Fee - verifyCost`. -/
def verifyJurorUtility (cfg : CourtConfig) : Rat :=
  cfg.tier0Fee - cfg.verifyCost

/-- Expected utility of a lazy Tier-0 juror who skips verification and errs with
probability `pErr` on an adversarial dispute. With probability `pErr * appealProb`,
the erroneous Tier-0 ruling is appealed and overturned at Tier 1, costing the juror
both the Tier-0 fee and `slashAmount cfg`. -/
def lazyJurorUtility (cfg : CourtConfig) (pErr : Rat) : Rat :=
  (1 - pErr * cfg.appealProb) * cfg.tier0Fee - pErr * cfg.appealProb * slashAmount cfg

/-- Expected utility of a losing party (invalid proof) who appeals a correct Tier-0
rejection to the Tier-1 human court. Even if Tier 1 had a small error rate `eps >= 0`,
we first model deterministic Tier-1 rejection of invalid proofs: the appellant forfeits
the Tier-1 appeal fee `tier1Fee cfg` (and `solverBond` if applicable).
With optional Tier-1 noise `eps` (`0 <= eps < 1`), expected payoff is
`eps * (cfg.bounty + tier1Fee cfg) - (1 - eps) * tier1Fee cfg`. -/
def griefingAppealUtility (cfg : CourtConfig) (tier1ErrorProb : Rat) : Rat :=
  tier1ErrorProb * cfg.bounty - (1 - tier1ErrorProb) * tier1Fee cfg

/-- Expected utility of a bounty solver submitting an honest proof (`honestValid`)
who earns the bounty `B` minus honest proof-writing cost `proofCost`. -/
def honestSolverUtility (cfg : CourtConfig) : Rat :=
  cfg.bounty - cfg.proofCost

/-- Expected utility of a solver submitting a `specGamed` proof (passes Tier-0 Lean 4
check via vacuous/gamed spec). Poster challenges to Tier 1; with probability `q`,
human jurors catch the spec exploit, denying the bounty and slashing `solverBond`
plus charging `tier1Fee`. With probability `1 - q`, the solver captures `bounty`. -/
def specGamingSolverUtility (cfg : CourtConfig) : Rat :=
  (1 - cfg.specCatchProb) * cfg.bounty -
    cfg.specCatchProb * (cfg.solverBond + tier1Fee cfg)

end KlerosElenchus
