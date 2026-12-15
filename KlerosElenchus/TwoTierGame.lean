/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Payoffs

namespace KlerosElenchus

/-- Expected Tier-0 juror payoff under a given `JurorStrategy`. -/
def tier0JurorPayoff (cfg : CourtConfig) : JurorStrategy → Rat
  | .verify    => verifyJurorUtility cfg
  | .lazy pErr => lazyJurorUtility cfg pErr

/-- Extensive-form outcome summary of the 2-tier Agentic -> Human escalation game. -/
structure TwoTierOutcome where
  tier0Ruling : Ruling
  appealed : Bool
  finalRuling : Ruling
  deriving DecidableEq, Repr

/-- Canonical Tier-0 deterministic verifier ruling for a given `ProofQuality`.
Note that `specGamed` passes Tier-0 deterministic Lean 4 type/axiom checks and
therefore receives `paySolver` at Tier 0, requiring Tier-1 human escalation. -/
def tier0DeterministicRuling : ProofQuality → Ruling
  | .honestValid => .paySolver
  | .specGamed   => .paySolver
  | .invalid     => .refundPoster

/-- Canonical Tier-1 human court ruling for a given `ProofQuality`.
Human specialists detect the specification gap on `specGamed` and rule `refundPoster`. -/
def tier1HumanRuling : ProofQuality → Ruling
  | .honestValid => .paySolver
  | .specGamed   => .refundPoster
  | .invalid     => .refundPoster

/-- Incentive-compatibility condition: honest verification strictly dominates lazy
guessing with error probability `pErr`. -/
def HonestVerificationDominant (cfg : CourtConfig) (pErr : Rat) : Prop :=
  tier0JurorPayoff cfg (.lazy pErr) < tier0JurorPayoff cfg .verify

/-- Expected utility of a verifying Tier-0 juror when `incoherentPeers` other jurors
are lazy (erring with probability `pErr`), accounting for non-negative coherence
redistribution from slashed peers (`verifyJurorUtility + bonus >= verifyJurorUtility`). -/
def panelVerifyUtility (cfg : CourtConfig) (incoherentPeers : Nat) (pErr : Rat) : Rat :=
  verifyJurorUtility cfg +
    pErr * cfg.appealProb *
      (((incoherentPeers : Int) : Rat) * slashAmount cfg / ((cfg.panelSize : Int) : Rat))

/-- Expected utility of a lazy Tier-0 juror when `coherentPeers` other jurors verify.
If `coherentPeers >= majorityThreshold cfg.panelSize`, the lazy juror is immediately
incoherent with the Tier-0 majority (slashed with probability `pErr`, without even
needing an appeal); otherwise slashing occurs with probability `pErr * appealProb`. -/
def panelLazyUtility (cfg : CourtConfig) (coherentPeers : Nat) (pErr : Rat) : Rat :=
  let effectiveSlashProb :=
    if majorityThreshold cfg.panelSize ≤ coherentPeers then pErr else pErr * cfg.appealProb
  (1 - effectiveSlashProb) * cfg.tier0Fee - effectiveSlashProb * slashAmount cfg

/-- Symmetric Nash Equilibrium condition: when all `n - 1` other jurors verify
honestly, unilateral deviation to `lazy pErr` is strictly unprofitable for every
error rate `pErr` in `[pErrMin, 1]`. -/
def HonestVerifyNashEquilibriumAt (cfg : CourtConfig) (pErrMin : Rat) : Prop :=
  ∀ pErr : Rat, pErrMin ≤ pErr → pErr ≤ 1 →
    panelLazyUtility cfg (cfg.panelSize - 1) pErr < panelVerifyUtility cfg 0 pErr

/-- Anti-griefing condition: appealing an invalid proof when Tier 1 has error rate
`tier1ErrorProb` yields strictly negative expected utility. -/
def AntiGriefing (cfg : CourtConfig) (tier1ErrorProb : Rat) : Prop :=
  griefingAppealUtility cfg tier1ErrorProb < 0

/-- Poster's expected net gain from appealing a Tier-0 `paySolver` ruling under
Kleros Court #34 two-sided appeal crowdfunding (`K`, `m_w`, `m_l`), when the poster
assigns posterior probability `rho in (0, 1]` that the proof is `specGamed`:
- With probability `rho * q` (appeal succeeds), poster recovers `B + winnerAppealNetBonus cfg`.
- With probability `1 - rho * q` (appeal fails), poster forfeits `loserAppealStake cfg`. -/
def posterSpecAppealUtility (cfg : CourtConfig) (rho : Rat) : Rat :=
  rho * cfg.specCatchProb * (cfg.bounty + winnerAppealNetBonus cfg) -
    (1 - rho * cfg.specCatchProb) * loserAppealStake cfg

/-- Appeal rationality condition (assuming the poster detects a gamed spec, `rho = 1`):
positive expected return under Court #34's two-sided appeal crowdfunding payoff.
(Replaces the earlier `f1 < B` heuristic per Kleros research feedback.) -/
def AppealRational (cfg : CourtConfig) : Prop :=
  0 < posterSpecAppealUtility cfg 1

/-- Specification-gap deterrence **conditional on a filed Tier-1 appeal**
(`pSpecAppeal = 1`): submitting a gamed spec yields strictly less expected utility
than an honest proof, AND strictly negative expected utility without an honest proof. -/
def SpecGapDeterredOnAppeal (cfg : CourtConfig) : Prop :=
  specGamingSolverUtilityOnAppeal cfg < honestSolverUtility cfg ∧
  specGamingSolverUtilityOnAppeal cfg < 0

end KlerosElenchus
