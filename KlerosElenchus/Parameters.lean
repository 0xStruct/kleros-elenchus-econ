/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.BriberyBounds

namespace KlerosElenchus

/-- Decidable boolean check for `ValidConfig`. -/
def isValidConfigBool (cfg : CourtConfig) : Bool :=
  decide (0 < cfg.bounty) &&
  decide (0 ≤ cfg.proofCost) &&
  decide (cfg.proofCost < cfg.bounty) &&
  decide (0 ≤ cfg.solverBond) &&
  decide (0 < cfg.jurorStake) &&
  decide (0 < cfg.slashFraction) &&
  decide (cfg.slashFraction ≤ 1) &&
  decide (0 < cfg.tier0Fee) &&
  decide (1 < cfg.appealMultiplier) &&
  decide (0 < cfg.appealPanelSize) &&
  decide (1 < cfg.winnerAppealMult) &&
  decide (1 < cfg.loserAppealMult) &&
  decide (0 < cfg.verifyCost) &&
  decide (0 < cfg.appealProb) &&
  decide (cfg.appealProb ≤ 1) &&
  decide (0 < cfg.specCatchProb) &&
  decide (cfg.specCatchProb ≤ 1) &&
  decide (0 < cfg.panelSize)

/-- Decidable safety certificate checking all economic invariants for a `CourtConfig`
under assumed Tier-1 error bound `eps` and minimum lazy-juror error rate `pErr`. -/
def isSafeConfig (cfg : CourtConfig) (eps pErr : Rat) : Bool :=
  isValidConfigBool cfg &&
  decide (0 ≤ eps) &&
  decide (eps < 1) &&
  decide (0 < pErr) &&
  decide (pErr ≤ 1) &&
  decide (cfg.verifyCost < pErr * cfg.appealProb * slashAmount cfg) &&
  decide (cfg.verifyCost < cfg.appealProb * slashAmount cfg) &&
  decide (eps * (cfg.bounty + winnerAppealNetBonus cfg) <
    (1 - eps) * loserAppealStake cfg) &&
  decide ((1 - cfg.specCatchProb) * loserAppealStake cfg <
    cfg.specCatchProb * (cfg.bounty + winnerAppealNetBonus cfg)) &&
  decide (cfg.proofCost <
    cfg.specCatchProb * (cfg.bounty + cfg.solverBond + winnerAppealStake cfg) -
    (1 - cfg.specCatchProb) * loserAppealNetBonus cfg) &&
  decide ((1 - cfg.specCatchProb) * (cfg.bounty + loserAppealNetBonus cfg) <
    cfg.specCatchProb * (cfg.solverBond + winnerAppealStake cfg)) &&
  decide (cfg.bounty ≤ minPanelBribeCost cfg)

/-- Combined safety property guaranteed by `isSafeConfig`. -/
structure SafeConfigCert (cfg : CourtConfig) (eps pErr : Rat) : Prop where
  valid : ValidConfig cfg
  honestDom : HonestVerificationDominant cfg pErr
  honestDomRubber : HonestVerificationDominant cfg 1
  honestNash : HonestVerifyNashEquilibriumAt cfg pErr
  antiGrief : AntiGriefing cfg eps
  appealRational : AppealRational cfg
  specDet : SpecGapDeterredOnAppeal cfg
  bribeProof : cfg.bounty ≤ minPanelBribeCost cfg

theorem isValidConfigBool_sound (cfg : CourtConfig)
    (h : isValidConfigBool cfg = true) : ValidConfig cfg := by
  unfold isValidConfigBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hpc0⟩, hpc1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hK⟩, hmw⟩, hml⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  exact {
    bounty_pos := h1
    proofCost_nonneg := hpc0
    proofCost_lt_bounty := hpc1
    solverBond_nonneg := h2
    jurorStake_pos := h3
    slash_pos := h4
    slash_le_one := h5
    tier0Fee_pos := h6
    appealMult_gt_one := h7
    appealPanelSize_pos := hK
    winnerAppealMult_gt_one := hmw
    loserAppealMult_gt_one := hml
    verifyCost_pos := h8
    appealProb_pos := h9
    appealProb_le_one := h10
    specCatchProb_pos := h11
    specCatchProb_le_one := h12
    panelSize_pos := h13
  }

/-- **Theorem 5 (Soundness of `isSafeConfig`):**
Whenever `isSafeConfig cfg eps pErr = true`, all economic security properties hold. -/
theorem isSafeConfig_sound (cfg : CourtConfig) (eps pErr : Rat)
    (h : isSafeConfig cfg eps pErr = true) :
    SafeConfigCert cfg eps pErr := by
  unfold isSafeConfig at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hVal, _heps0⟩, _heps1⟩, hpErr0⟩, _hpErr1⟩, hTh1⟩, hTh1R⟩, hTh2⟩, hAppEv⟩, hProofCost⟩, hTh3⟩, hTh4⟩
  have hv : ValidConfig cfg := isValidConfigBool_sound cfg hVal
  have hAppRat : AppealRational cfg := by
    unfold AppealRational posterSpecAppealUtility
    grind
  exact {
    valid := hv
    honestDom := honest_verification_dominant cfg hv pErr hpErr0 hTh1
    honestDomRubber := honest_verification_dominant_rubber_stamp cfg hv hTh1R
    honestNash := honest_verify_nash_equilibrium cfg hv pErr hpErr0 hTh1
    antiGrief := anti_griefing_appeal cfg hv eps hTh2
    appealRational := hAppRat
    specDet := spec_gap_deterred cfg hv hProofCost hTh3
    bribeProof := hTh4
  }

/-- Stressed `CourtConfig` under a `PNK`-vs-bounty price drawdown factor `gamma in (0, 1]`. -/
def stressConfig (cfg : CourtConfig) (gamma : Rat) : CourtConfig :=
  { cfg with jurorStake := gamma * cfg.jurorStake }

/-- Decidable certificate checking that `cfg` remains safe both at nominal `PNK`
value and under a `PNK` drawdown factor `gamma in (0, 1]`. -/
def isSafeConfigWithStress (cfg : CourtConfig) (eps pErr gamma : Rat) : Bool :=
  decide (0 < gamma) &&
  decide (gamma ≤ 1) &&
  isSafeConfig cfg eps pErr &&
  isSafeConfig (stressConfig cfg gamma) eps pErr

theorem isSafeConfigWithStress_sound (cfg : CourtConfig) (eps pErr gamma : Rat)
    (h : isSafeConfigWithStress cfg eps pErr gamma = true) :
    SafeConfigCert cfg eps pErr ∧ SafeConfigCert (stressConfig cfg gamma) eps pErr := by
  unfold isSafeConfigWithStress at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨_, _⟩, hNom⟩, hStress⟩
  exact ⟨isSafeConfig_sound cfg eps pErr hNom,
         isSafeConfig_sound (stressConfig cfg gamma) eps pErr hStress⟩

end KlerosElenchus
