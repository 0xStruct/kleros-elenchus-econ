/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas

namespace KlerosElenchus

/-- Canonical Kleros V2 ruling outcomes for a proof-gated bounty dispute. -/
inductive Ruling where
  | refuse       -- 0: Refuse to arbitrate / escalate
  | paySolver    -- 1: Release escrowed bounty to solver
  | refundPoster -- 2: Refund escrowed bounty to poster
  deriving DecidableEq, Repr

/-- True underlying quality of a solver's submitted proof artifact. -/
inductive ProofQuality where
  | honestValid -- Passes Tier-0 Lean 4 check and satisfies Tier-1 human spec intent
  | specGamed   -- Passes Tier-0 Lean 4 check via vacuous/gamed spec; caught at Tier 1 w.p. q
  | invalid     -- Fails Tier-0 deterministic Lean 4 check
  deriving DecidableEq, Repr

/-- Strategy available to a Tier-0 (Agentic Court) juror. -/
inductive JurorStrategy where
  | verify               -- Runs sandboxed Lean 4 verifier (pays verifyCost)
  | lazy (pErr : Rat)    -- Skips verification; errs with probability pErr in (0, 1]
  deriving DecidableEq, Repr

/-- Economic and protocol parameters for a 2-tier Elenchus Court.
All monetary quantities are denominated in a common numeraire (e.g., ETH-equivalent
or USD-equivalent) over exact rationals `Rat`. -/
structure CourtConfig where
  /-- Escrowed bounty value `B > 0`. -/
  bounty : Rat
  /-- Solver effort/compute cost `c_proof >= 0` to produce an honest proof. -/
  proofCost : Rat
  /-- Solver submission bond `b_s >= 0` forfeited if caught gaming the spec or losing appeal. -/
  solverBond : Rat
  /-- Per-juror PNK stake `s > 0` in Tier 0 (Agentic Court). -/
  jurorStake : Rat
  /-- Slashing fraction `alpha in (0, 1]` applied to incoherent Tier-0 jurors. -/
  slashFraction : Rat
  /-- Per-juror Tier-0 arbitration fee `f_0 > 0`. -/
  tier0Fee : Rat
  /-- Appeal fee multiplier `beta > 1`; per-juror Tier-1 fee is `f_1 = beta * tier0Fee`. -/
  appealMultiplier : Rat
  /-- Number of jurors `K >= 1` in the Tier-1 appeal court. -/
  appealPanelSize : Nat
  /-- Total appeal stake multiplier `m_w > 1` for the previous-round winner (Kleros Court #34: `2` = 100% stake + 100% fee). -/
  winnerAppealMult : Rat
  /-- Total appeal stake multiplier `m_l > 1` for the previous-round loser (Kleros Court #34: `3` = 200% stake + 100% fee). -/
  loserAppealMult : Rat
  /-- Computational cost `c_v > 0` for a Tier-0 juror to run the Lean 4 verifier. -/
  verifyCost : Rat
  /-- Probability `p_appeal in (0, 1]` that a wronged party appeals an erroneous Tier-0 ruling. -/
  appealProb : Rat
  /-- Probability `q in (0, 1]` that Tier-1 human jurors catch a specification-gap exploit. -/
  specCatchProb : Rat
  /-- Number of jurors `n >= 1` drawn on a Tier-0 panel. -/
  panelSize : Nat
  deriving DecidableEq, Repr

/-- Well-formedness invariants for `CourtConfig`. -/
structure ValidConfig (cfg : CourtConfig) : Prop where
  bounty_pos : 0 < cfg.bounty
  proofCost_nonneg : 0 ≤ cfg.proofCost
  proofCost_lt_bounty : cfg.proofCost < cfg.bounty
  solverBond_nonneg : 0 ≤ cfg.solverBond
  jurorStake_pos : 0 < cfg.jurorStake
  slash_pos : 0 < cfg.slashFraction
  slash_le_one : cfg.slashFraction ≤ 1
  tier0Fee_pos : 0 < cfg.tier0Fee
  appealMult_gt_one : 1 < cfg.appealMultiplier
  appealPanelSize_pos : 0 < cfg.appealPanelSize
  winnerAppealMult_gt_one : 1 < cfg.winnerAppealMult
  loserAppealMult_gt_one : 1 < cfg.loserAppealMult
  verifyCost_pos : 0 < cfg.verifyCost
  appealProb_pos : 0 < cfg.appealProb
  appealProb_le_one : cfg.appealProb ≤ 1
  specCatchProb_pos : 0 < cfg.specCatchProb
  specCatchProb_le_one : cfg.specCatchProb ≤ 1
  panelSize_pos : 0 < cfg.panelSize

/-- Majority threshold `floor(n / 2) + 1` required to control a Tier-0 panel of size `n`. -/
def majorityThreshold (n : Nat) : Nat :=
  n / 2 + 1

theorem majorityThreshold_pos (n : Nat) : 0 < majorityThreshold n := by
  unfold majorityThreshold
  omega

theorem majorityThreshold_le (n : Nat) (hn : 0 < n) : majorityThreshold n ≤ n := by
  unfold majorityThreshold
  omega

end KlerosElenchus
