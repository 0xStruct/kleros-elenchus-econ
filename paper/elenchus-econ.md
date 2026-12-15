# Kleros Elenchus: Machine-Checked Cryptoeconomics for Two-Tier Agentic-to-Human Arbitration

**Author:** 0xStruct  
**Repository:** `kleros-elenchus-econ` (Track 2 of the Kleros Elenchus Suite)  
**Toolchain:** Lean 4 (`v4.36.0`, exact rational arithmetic `Rat`, zero external axioms beyond standard Lean core)

---

## Abstract

Kleros V2 introduces modular **Dispute Kits** and **Agentic Commerce Courts (Court #34)** where fast, low-cost AI/automated jurors adjudicate initial disputes and contested rulings escalate to human specialist courts. While this two-tier architecture unlocks machine-speed resolution for verifiable deliverables (such as formal proofs, smart-contract invariants, and AI-generated code), its security depends on delicate incentive inequalities: automated jurors must not rubber-stamp, losing parties must not grief the human court, solvers must not game weak specifications, and bribery must remain unprofitable.

We formalize this two-tier escalation game in **Lean 4** and prove five core safety theorems, together with a computable, sound parameter certificate (`isSafeConfig`) that exports verified court presets to `safe-params.json` for direct consumption by on-chain Kleros V2 Dispute Kits (`kleros-elenchus-kit`).

---

## 1. Two-Tier Model (`Basic.lean`, `Payoffs.lean`, `TwoTierGame.lean`)

A `CourtConfig` specifies exact rational parameters:
- $B > 0$: escrowed bounty (`bounty`),
- $b_s \ge 0$: solver submission bond (`solverBond`),
- $s > 0$: per-juror `PNK` stake in Tier 0 (`jurorStake`),
- $\alpha \in (0, 1]$: slashing fraction (`slashFraction`),
- $f_0 > 0$: per-juror Tier-0 fee (`tier0Fee`),
- $\beta > 1$: appeal multiplier (`appealMultiplier`, so Tier-1 fee $f_1 = \beta f_0$),
- $c_v > 0$: deterministic verification cost (`verifyCost`),
- $p_{\text{appeal}} \in (0, 1]$: probability a wronged party appeals an erroneous Tier-0 ruling (`appealProb`),
- $q \in (0, 1]$: probability Tier-1 human jurors catch a specification-gap exploit (`specCatchProb`),
- $n \ge 1$: Tier-0 panel size (`panelSize`, majority threshold $\lfloor n/2 \rfloor + 1$).

A proof submission has quality `ProofQuality`:
1. `honestValid`: passes Tier-0 deterministic checking and satisfies Tier-1 human specification intent.
2. `specGamed`: passes Tier-0 deterministic checking (e.g., via a vacuous spec `False → P`), but fails Tier-1 human review with probability $q$.
3. `invalid`: fails Tier-0 deterministic checking.

---

## 2. Proven Theorems (`Equilibria.lean`, `BriberyBounds.lean`, `Parameters.lean`)

| Theorem | Lean 4 Identifier | Guarantee |
| :--- | :--- | :--- |
| **Theorem 1 (Anti-Rubber-Stamping)** | `KlerosElenchus.honest_verification_dominant` | If $c_v < p_{\text{err}} \cdot p_{\text{appeal}} \cdot (\alpha s)$, running the deterministic verifier strictly dominates lazy guessing (`lazy pErr`). |
| **Theorem 1a (Unconditional Rubber-Stamping)** | `KlerosElenchus.honest_verification_dominant_rubber_stamp` | Specializes Theorem 1 to $p_{\text{err}} = 1$: $c_v < p_{\text{appeal}} \cdot (\alpha s)$. |
| **Theorem 1b (Multi-Juror Nash Equilibrium)** | `KlerosElenchus.honest_verify_nash_equilibrium` | For all lazy strategies with error rate $p_{\text{err}} \in [p_{\text{err,min}}, 1]$ (default $p_{\text{err,min}} = 1/2$), all-verify is a strict symmetric Nash equilibrium (`HonestVerifyNashEquilibriumAt`). |
| **Theorem 2 (Anti-Griefing)** | `KlerosElenchus.anti_griefing_appeal` | If Tier-1 error $\epsilon$ satisfies $\epsilon(B + (m_w - 1) K f_1) < (1 - \epsilon) m_l K f_1$, appealing an invalid proof has strictly negative expected utility. |
| **Theorem 2a (Appeal Rationality)** | `KlerosElenchus.AppealRational` | Enforces positive poster appeal EV $q(B + (m_w - 1) K f_1) - (1 - q) m_l K f_1 > 0$ under Court #34 two-sided crowdfunding. |
| **Theorem 3a (Honest Dominance, On Appeal)** | `KlerosElenchus.spec_gap_dominated_by_honest` | Conditional on a funded Tier-1 appeal, `specGamed` yields strictly lower expected utility than `honestValid`. |
| **Theorem 3b (Spec-Gap Deterrence, On Appeal)** | `KlerosElenchus.spec_gap_deterred` | Conditional on a funded Tier-1 appeal (`SpecGapDeterredOnAppeal`), if $(1 - q)(B + (m_l - 1) K f_1) < q(b_s + m_w K f_1)$, `specGamed` has strictly negative expected utility. |
| **Theorem 3c (Poster Belief Threshold)** | `KlerosElenchus.poster_appeal_positive_iff` | Under partial information ($\rho \in (0, 1]$), a poster's unconditional appeal EV is positive iff $m_l K f_1 < \rho q (B + (m_w - 1) K f_1 + m_l K f_1)$. |
| **Theorem 4 ($p + \epsilon$ Bribery Bound)** | `KlerosElenchus.bribery_cost_lower_bound` | Corrupting $k \ge \lfloor n/2 \rfloor + 1$ Tier-0 jurors requires total spend $> (\lfloor n/2 \rfloor + 1) \cdot (p_{\text{appeal}}(f_0 + \alpha s) - c_v)$. |
| **Theorem 4a (Bribery Unprofitable)** | `KlerosElenchus.bribery_unprofitable` | When $B \le \text{minPanelBribeCost}$, any successful majority bribery attack costs strictly more than $B$. |
| **Theorem 5 (Certificate Soundness)** | `KlerosElenchus.isSafeConfig_sound` | `isSafeConfig cfg eps pErr = true` implies `SafeConfigCert cfg eps pErr` (all security properties simultaneously). |
| **Theorem 5a (PNK Drawdown Stress)** | `KlerosElenchus.isSafeConfigWithStress_sound` | `isSafeConfigWithStress cfg eps pErr gamma = true` certifies safety both nominally and under a $(1 - \gamma)$ `PNK` price crash. |

---

## 3. Verified Parameter Presets (`Presets.lean`, `safe-params.json`)

Running `lake exe elenchus-export` validates and emits `safe-params.json` (schema `0.3.0`), certified both nominally and under a 50% `PNK` drawdown ($\gamma = 1/2$) with Court #34 two-sided appeal multipliers ($m_w = 2, m_l = 3$):
- **`micro_bounty` ($B = 500$, $q = 90\%$):** $b_s = 50$, $s = 2100$, $\alpha = 1/5$, $f_0 = 5$, $K = 5$, $f_1 = 10$ (winner stake = \$100, loser stake = \$150), $n = 5$ $\implies \text{minPanelBribeCost} = 1018.5$ nominal ($514.5 > 500$ under 50% `PNK` crash).
- **`standard_audit_bounty` ($B = 5000$, $q = 90\%$):** $b_s = 500$, $s = 8500$, $\alpha = 1/2$, $f_0 = 25$, $K = 7$, $f_1 = 50$ (winner stake = \$700, loser stake = \$1050), $n = 5$ $\implies \text{minPanelBribeCost} = 10254$ nominal ($5154 > 5000$ under 50% `PNK` crash).
- **`borderline_case` ($B = 500$, $q = 60\%$, $p_{\text{appeal}} = 60\%$):** $b_s = 350$, $s = 2900$, $\alpha = 1/5$, $f_0 = 5$, $K = 5$, $f_1 = 10$, $n = 5$ $\implies \text{minPanelBribeCost} = 529.5 > 500$ under 50% `PNK` crash.

*(Notably, our formalization caught that a 3-juror panel with $s = 500, \alpha = 1/5$ yields $\text{minPanelBribeCost} = 167 < 500$, making `micro_bounty` bribable; `Tests.lean` includes `underCollateralizedConfig_rejected` as a machine-checked regression test.)*

---

## 4. Next: `kleros-elenchus-kit` (Tracks 3 + 4)

The exported `safe-params.json` directly parameterizes `DisputeKitElenchus.sol` and `ElenchusEscrow.sol` on Arbitrum / Kleros V2, paired with a zero-`Mathlib` Lean 4 proof checker and formally verified juror policy kernel.
