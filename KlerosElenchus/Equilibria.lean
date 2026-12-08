/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.TwoTierGame

namespace KlerosElenchus

/-- **Theorem 1 (Anti-Rubber-Stamping / Honest Verification Dominance):**
If the expected slashing penalty `pErr * p_appeal * (alpha * s)` exceeds the
verification cost `c_v`, then running the Lean 4 verifier strictly dominates
lazy guessing for any rational Tier-0 juror. -/
theorem honest_verification_dominant
    (cfg : CourtConfig) (h : ValidConfig cfg)
    (pErr : Rat) (hpErr : 0 < pErr)
    (hThresh : cfg.verifyCost < pErr * cfg.appealProb * slashAmount cfg) :
    HonestVerificationDominant cfg pErr := by
  unfold HonestVerificationDominant tier0JurorPayoff verifyJurorUtility lazyJurorUtility
  have h1 : 0 < pErr * cfg.appealProb := Rat.mul_pos hpErr h.appealProb_pos
  have h2 : 0 < pErr * cfg.appealProb * cfg.tier0Fee := Rat.mul_pos h1 h.tier0Fee_pos
  grind

/-- Corollary of Theorem 1 for unconditional rubber-stamping (`pErr = 1`),
giving the clean inequality `c_v < p_appeal * (alpha * s)`. -/
theorem honest_verification_dominant_rubber_stamp
    (cfg : CourtConfig) (h : ValidConfig cfg)
    (hThresh : cfg.verifyCost < cfg.appealProb * slashAmount cfg) :
    HonestVerificationDominant cfg 1 := by
  apply honest_verification_dominant cfg h 1 (by decide)
  simpa using hThresh

/-- **Theorem 2 (Anti-Griefing Appeal Deterrence):**
If Tier 1's error probability `eps` satisfies `eps * B < (1 - eps) * f_1`,
then a losing party with an invalid proof has strictly negative expected utility
from appealing to the Tier-1 human court. -/
theorem anti_griefing_appeal
    (cfg : CourtConfig) (_h : ValidConfig cfg)
    (eps : Rat) (hThresh : eps * cfg.bounty < (1 - eps) * tier1Fee cfg) :
    AntiGriefing cfg eps := by
  unfold AntiGriefing griefingAppealUtility
  grind

/-- Corollary of Theorem 2 when Tier 1 deterministically rejects invalid proofs (`eps = 0`). -/
theorem anti_griefing_deterministic
    (cfg : CourtConfig) (h : ValidConfig cfg) :
    AntiGriefing cfg 0 := by
  apply anti_griefing_appeal cfg h 0
  have hf1 : 0 < tier1Fee cfg := tier1Fee_pos cfg h
  grind

/-- **Theorem 3a (Specification-Gap Dominated by Honest Proof):**
For any valid config (`q > 0`, `B > 0`, `b_s >= 0`, `f_1 > 0`), a `specGamed`
submission yields strictly lower expected utility than an `honestValid` proof. -/
theorem spec_gap_dominated_by_honest
    (cfg : CourtConfig) (h : ValidConfig cfg) :
    specGamingSolverUtility cfg < honestSolverUtility cfg := by
  unfold specGamingSolverUtility honestSolverUtility
  have hf1 : 0 < tier1Fee cfg := tier1Fee_pos cfg h
  have hSum : 0 < cfg.bounty + cfg.solverBond + tier1Fee cfg := by
    have hb := h.bounty_pos
    have hbs := h.solverBond_nonneg
    grind
  have hProd : 0 < cfg.specCatchProb * (cfg.bounty + cfg.solverBond + tier1Fee cfg) :=
    Rat.mul_pos h.specCatchProb_pos hSum
  grind

/-- **Theorem 3b (Specification-Gap Unprofitable Without Honest Proof):**
Even when an attacker cannot produce an honest proof (outside option `0`),
submitting a `specGamed` proof yields strictly negative expected utility whenever
`(1 - q) * B < q * (b_s + f_1)`. -/
theorem spec_gap_deterred
    (cfg : CourtConfig) (h : ValidConfig cfg)
    (hThresh : (1 - cfg.specCatchProb) * cfg.bounty <
      cfg.specCatchProb * (cfg.solverBond + tier1Fee cfg)) :
    SpecGapDeterred cfg := by
  refine ⟨spec_gap_dominated_by_honest cfg h, ?_⟩
  unfold specGamingSolverUtility
  grind

end KlerosElenchus
