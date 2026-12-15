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

/-- **Theorem 1b (Multi-Juror Panel Dominance & Symmetric Nash Equilibrium):**
For any number of verifying peers `coherentPeers` and any `incoherentPeers`,
`panelLazyUtility cfg coherentPeers pErr < panelVerifyUtility cfg incoherentPeers pErr`
whenever `c_v < pErr * p_appeal * (alpha * s)`.
In particular, all-verify is a strict symmetric Nash equilibrium (`HonestVerifyNashEquilibrium`). -/
theorem panel_verify_dominant
    (cfg : CourtConfig) (h : ValidConfig cfg)
    (pErr : Rat) (hpErr : 0 < pErr)
    (hThresh : cfg.verifyCost < pErr * cfg.appealProb * slashAmount cfg)
    (coherentPeers incoherentPeers : Nat) :
    panelLazyUtility cfg coherentPeers pErr <
      panelVerifyUtility cfg incoherentPeers pErr := by
  have hDom : lazyJurorUtility cfg pErr < verifyJurorUtility cfg :=
    honest_verification_dominant cfg h pErr hpErr hThresh
  have hBonusNonneg :
      0 ≤ pErr * cfg.appealProb *
        (((incoherentPeers : Int) : Rat) * slashAmount cfg / ((cfg.panelSize : Int) : Rat)) := by
    have h1 : 0 ≤ pErr * cfg.appealProb :=
      Rat.le_of_lt (Rat.mul_pos hpErr h.appealProb_pos)
    have hSlash : 0 ≤ slashAmount cfg := Rat.le_of_lt (slashAmount_pos cfg h)
    have hIncoh : (0 : Rat) ≤ ((incoherentPeers : Int) : Rat) := by exact_mod_cast Nat.zero_le _
    have hPanelPos : (0 : Rat) < ((cfg.panelSize : Int) : Rat) := by exact_mod_cast h.panelSize_pos
    have hInv : (0 : Rat) ≤ (((cfg.panelSize : Int) : Rat))⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hPanelPos)
    rw [Rat.div_def]
    exact Rat.mul_nonneg h1 (Rat.mul_nonneg (Rat.mul_nonneg hIncoh hSlash) hInv)
  have hVerifyGe : verifyJurorUtility cfg ≤ panelVerifyUtility cfg incoherentPeers pErr := by
    unfold panelVerifyUtility
    grind
  have hLazyLe : panelLazyUtility cfg coherentPeers pErr ≤ lazyJurorUtility cfg pErr := by
    unfold panelLazyUtility lazyJurorUtility
    split
    · have hProb : pErr * cfg.appealProb ≤ pErr := by
        have hOne : cfg.appealProb ≤ 1 := h.appealProb_le_one
        have hpErrLe : 0 ≤ pErr := Rat.le_of_lt hpErr
        have := Rat.mul_le_mul_of_nonneg_left hOne hpErrLe
        simpa using this
      have hFee : 0 ≤ cfg.tier0Fee := Rat.le_of_lt h.tier0Fee_pos
      have hSlash : 0 ≤ slashAmount cfg := Rat.le_of_lt (slashAmount_pos cfg h)
      have h1 : (1 - pErr) * cfg.tier0Fee ≤ (1 - pErr * cfg.appealProb) * cfg.tier0Fee := by
        apply Rat.mul_le_mul_of_nonneg_right _ hFee
        grind
      have h2 : pErr * cfg.appealProb * slashAmount cfg ≤ pErr * slashAmount cfg :=
        Rat.mul_le_mul_of_nonneg_right hProb hSlash
      grind
    · exact Rat.le_refl
  grind

theorem honest_verify_nash_equilibrium
    (cfg : CourtConfig) (h : ValidConfig cfg)
    (pErrMin : Rat) (hpErrMin : 0 < pErrMin)
    (hThresh : cfg.verifyCost < pErrMin * cfg.appealProb * slashAmount cfg) :
    HonestVerifyNashEquilibriumAt cfg pErrMin := by
  intro pErr hpLo _hpHi
  have hpErr : 0 < pErr := by grind
  have hSlashPos : 0 < slashAmount cfg := slashAmount_pos cfg h
  have hAppPos : 0 < cfg.appealProb := h.appealProb_pos
  have hMono : pErrMin * cfg.appealProb * slashAmount cfg ≤
      pErr * cfg.appealProb * slashAmount cfg := by
    have h1 : pErrMin * cfg.appealProb ≤ pErr * cfg.appealProb :=
      Rat.mul_le_mul_of_nonneg_right hpLo (Rat.le_of_lt hAppPos)
    exact Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hSlashPos)
  have hThresh' : cfg.verifyCost < pErr * cfg.appealProb * slashAmount cfg := by
    grind
  exact panel_verify_dominant cfg h pErr hpErr hThresh' (cfg.panelSize - 1) 0

/-- **Theorem 2 (Anti-Griefing Appeal Deterrence, Two-Sided Crowdfunding):**
If Tier 1's error probability `eps` satisfies
`eps * (B + (m_w - 1) * K * f_1) < (1 - eps) * (m_l * K * f_1)`,
then a losing party with an invalid proof has strictly negative expected utility
from appealing to the Tier-1 human court. -/
theorem anti_griefing_appeal
    (cfg : CourtConfig) (_h : ValidConfig cfg)
    (eps : Rat)
    (hThresh : eps * (cfg.bounty + winnerAppealNetBonus cfg) <
      (1 - eps) * loserAppealStake cfg) :
    AntiGriefing cfg eps := by
  unfold AntiGriefing griefingAppealUtility
  grind

/-- Corollary of Theorem 2 when Tier 1 deterministically rejects invalid proofs (`eps = 0`). -/
theorem anti_griefing_deterministic
    (cfg : CourtConfig) (h : ValidConfig cfg) :
    AntiGriefing cfg 0 := by
  apply anti_griefing_appeal cfg h 0
  have hl : 0 < loserAppealStake cfg := loserAppealStake_pos cfg h
  grind

/-- **Theorem 3a (Specification-Gap Dominated by Honest Proof, Conditional on Appeal):**
When `proofCost < q * (B + b_s + m_w * K * f_1) - (1 - q) * (m_l - 1) * K * f_1`,
a `specGamed` submission appealed to Tier 1 yields strictly lower expected utility
than an `honestValid` proof. -/
theorem spec_gap_dominated_by_honest
    (cfg : CourtConfig) (_h : ValidConfig cfg)
    (hProofCost : cfg.proofCost <
      cfg.specCatchProb * (cfg.bounty + cfg.solverBond + winnerAppealStake cfg) -
      (1 - cfg.specCatchProb) * loserAppealNetBonus cfg) :
    specGamingSolverUtilityOnAppeal cfg < honestSolverUtility cfg := by
  unfold specGamingSolverUtilityOnAppeal honestSolverUtility
  grind

/-- **Theorem 3b (Specification-Gap Unprofitable Without Honest Proof, Conditional on Appeal):**
Conditional on a two-sided Tier-1 appeal being funded, submitting a `specGamed`
proof yields strictly negative expected utility whenever
`(1 - q) * (B + (m_l - 1) * K * f_1) < q * (b_s + m_w * K * f_1)`. -/
theorem spec_gap_deterred
    (cfg : CourtConfig) (h : ValidConfig cfg)
    (hProofCost : cfg.proofCost <
      cfg.specCatchProb * (cfg.bounty + cfg.solverBond + winnerAppealStake cfg) -
      (1 - cfg.specCatchProb) * loserAppealNetBonus cfg)
    (hThresh : (1 - cfg.specCatchProb) * (cfg.bounty + loserAppealNetBonus cfg) <
      cfg.specCatchProb * (cfg.solverBond + winnerAppealStake cfg)) :
    SpecGapDeterredOnAppeal cfg := by
  refine ⟨spec_gap_dominated_by_honest cfg h hProofCost, ?_⟩
  unfold specGamingSolverUtilityOnAppeal
  grind

/-- **Theorem 3c (Poster Appeal Threshold Under Uncertainty):**
A poster with belief `rho` that a Tier-0-passing proof is `specGamed` has strictly
positive expected utility from appealing iff
`loserAppealStake cfg < rho * q * (B + winnerAppealNetBonus cfg + loserAppealStake cfg)`. -/
theorem poster_appeal_positive_iff
    (cfg : CourtConfig) (rho : Rat) :
    0 < posterSpecAppealUtility cfg rho ↔
      loserAppealStake cfg <
        rho * cfg.specCatchProb *
          (cfg.bounty + winnerAppealNetBonus cfg + loserAppealStake cfg) := by
  unfold posterSpecAppealUtility
  constructor <;> intro h <;> grind

end KlerosElenchus
