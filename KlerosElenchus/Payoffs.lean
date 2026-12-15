/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Basic

namespace KlerosElenchus

/-- Per-juror Tier-1 human appeal fee `f_1 = beta * f_0`. -/
def tier1Fee (cfg : CourtConfig) : Rat :=
  cfg.appealMultiplier * cfg.tier0Fee

/-- Total Tier-0 arbitration fee charged up front across all `panelSize` jurors. -/
def totalTier0Fee (cfg : CourtConfig) : Rat :=
  ((cfg.panelSize : Int) : Rat) * cfg.tier0Fee

/-- Base Tier-1 juror fee pool `K * f_1` paid to the `appealPanelSize` jurors. -/
def totalTier1JurorFee (cfg : CourtConfig) : Rat :=
  ((cfg.appealPanelSize : Int) : Rat) * tier1Fee cfg

/-- Appeal deposit required from the previous-round winner: `m_w * K * f_1`
(e.g., `2 * K * f_1` for Kleros Court #34's 100% stake multiplier). -/
def winnerAppealStake (cfg : CourtConfig) : Rat :=
  cfg.winnerAppealMult * totalTier1JurorFee cfg

/-- Appeal deposit required from the previous-round loser: `m_l * K * f_1`
(e.g., `3 * K * f_1` for Kleros Court #34's 200% stake multiplier). -/
def loserAppealStake (cfg : CourtConfig) : Rat :=
  cfg.loserAppealMult * totalTier1JurorFee cfg

/-- Net bonus `(m_w - 1) * K * f_1` won by a successful losing-side appellant
from the previous-round winner's deposit after paying `K * f_1` to appeal jurors. -/
def winnerAppealNetBonus (cfg : CourtConfig) : Rat :=
  (cfg.winnerAppealMult - 1) * totalTier1JurorFee cfg

/-- Net bonus `(m_l - 1) * K * f_1` won by the previous-round winner if they
defend the appeal after paying `K * f_1` to appeal jurors. -/
def loserAppealNetBonus (cfg : CourtConfig) : Rat :=
  (cfg.loserAppealMult - 1) * totalTier1JurorFee cfg

/-- Stake slashed from an incoherent Tier-0 juror `alpha * s`. -/
def slashAmount (cfg : CourtConfig) : Rat :=
  cfg.slashFraction * cfg.jurorStake

theorem tier1Fee_pos (cfg : CourtConfig) (h : ValidConfig cfg) : 0 < tier1Fee cfg := by
  unfold tier1Fee
  exact Rat.mul_pos (Trans.trans (by decide : (0 : Rat) < 1) h.appealMult_gt_one) h.tier0Fee_pos

theorem totalTier1JurorFee_pos (cfg : CourtConfig) (h : ValidConfig cfg) :
    0 < totalTier1JurorFee cfg := by
  unfold totalTier1JurorFee
  have hK : (0 : Rat) < ((cfg.appealPanelSize : Int) : Rat) := by
    exact_mod_cast h.appealPanelSize_pos
  exact Rat.mul_pos hK (tier1Fee_pos cfg h)

theorem loserAppealStake_pos (cfg : CourtConfig) (h : ValidConfig cfg) :
    0 < loserAppealStake cfg := by
  unfold loserAppealStake
  exact Rat.mul_pos (Trans.trans (by decide : (0 : Rat) < 1) h.loserAppealMult_gt_one)
    (totalTier1JurorFee_pos cfg h)

theorem slashAmount_pos (cfg : CourtConfig) (h : ValidConfig cfg) : 0 < slashAmount cfg := by
  unfold slashAmount
  exact Rat.mul_pos h.slash_pos h.jurorStake_pos

/-- Expected utility of an honest Tier-0 juror who runs the Lean 4 verifier (`verifyCost`). -/
def verifyJurorUtility (cfg : CourtConfig) : Rat :=
  cfg.tier0Fee - cfg.verifyCost

/-- Expected utility of a lazy Tier-0 juror who skips verification and errs with
probability `pErr` on an adversarial dispute. -/
def lazyJurorUtility (cfg : CourtConfig) (pErr : Rat) : Rat :=
  (1 - pErr * cfg.appealProb) * cfg.tier0Fee - pErr * cfg.appealProb * slashAmount cfg

/-- Expected utility of a losing party (invalid proof) who triggers a two-sided
Tier-1 appeal (posting `loserAppealStake cfg`). With Tier-1 error rate `eps`,
they win `B + winnerAppealNetBonus cfg` w.p. `eps` and lose `loserAppealStake cfg`
w.p. `1 - eps`. -/
def griefingAppealUtility (cfg : CourtConfig) (tier1ErrorProb : Rat) : Rat :=
  tier1ErrorProb * (cfg.bounty + winnerAppealNetBonus cfg) -
    (1 - tier1ErrorProb) * loserAppealStake cfg

/-- Expected utility of a bounty solver submitting an honest proof (`honestValid`)
who earns the bounty `B` minus honest proof-writing cost `proofCost`. -/
def honestSolverUtility (cfg : CourtConfig) : Rat :=
  cfg.bounty - cfg.proofCost

/-- Expected utility of a solver submitting a `specGamed` proof **conditional on a
two-sided Tier-1 appeal being funded**:
- With probability `1 - q` (appeal fails), solver keeps `B` + `loserAppealNetBonus cfg`.
- With probability `q` (appeal succeeds), solver forfeits `solverBond + winnerAppealStake cfg`. -/
def specGamingSolverUtilityOnAppeal (cfg : CourtConfig) : Rat :=
  (1 - cfg.specCatchProb) * (cfg.bounty + loserAppealNetBonus cfg) -
    cfg.specCatchProb * (cfg.solverBond + winnerAppealStake cfg)

/-- Expected utility of a solver submitting a `specGamed` proof when the poster
files a Tier-1 appeal with probability `pSpecAppeal in [0, 1]`. -/
def specGamingSolverUtility (cfg : CourtConfig) (pSpecAppeal : Rat) : Rat :=
  (1 - pSpecAppeal) * cfg.bounty + pSpecAppeal * specGamingSolverUtilityOnAppeal cfg

end KlerosElenchus
