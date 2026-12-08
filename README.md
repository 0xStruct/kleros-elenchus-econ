<p align="left">
  <img src="assets/logo.svg" width="56" alt="Kleros Elenchus logo" />
</p>

# `kleros-elenchus-econ`

> **Deterministic Gate. Adversarial Truth.**
> Track 2 of the Kleros Elenchus Suite — Machine-checked cryptoeconomics and mechanism design in Lean 4 for Kleros V2’s 2-tier **Agentic → Human** dispute resolution architecture (Court #34).

* **Landing Page & Interactive Simulator:** Open [`docs/index.html`](docs/index.html) (and [`docs/demo.html`](docs/demo.html), GitHub Pages ready) to explore presets, PNK drawdown stress-testing, and 2-tier escalation flows.

## Kleros Elenchus Suite

| Repo | Track | Focus |
| :--- | :---: | :--- |
| **`kleros-elenchus-econ`** *(this repo)* | Track 2 | Lean 4 game-theoretic proofs, bribery bounds, & `safe-params.json` exporter |
| `kleros-elenchus-kit` | Tracks 3 + 4 | Kleros V2 `IDisputeKit`, `ElenchusEscrow`, Lean 4 Proof Checker, & Verified Policy Kernel |

## What Is Formalized

1. **Anti-Rubber-Stamping (`honest_verification_dominant`):** Exact condition ($\alpha \cdot s \cdot p_{\text{appeal}} > c_v$) under which rational Tier-0 agent jurors strictly prefer running the deterministic verifier over guessing.
2. **Anti-Griefing (`anti_griefing_appeal`):** Minimum appeal bond multiplier $\beta$ ensuring that appealing a genuinely invalid proof yields strictly negative expected utility.
3. **Specification-Gap Deterrence (`spec_gap_deterred`):** Penalty/bond condition under which rational solvers prefer honest proofs over vacuous or gamed specifications, given human Tier-1 detection probability $q$.
4. **$p + \epsilon$ Bribery Cost Lower Bound (`bribery_cost_lower_bound`):** Minimum attacker budget required to corrupt a Tier-0 panel of size $n$.
5. **Soundness of `isSafeConfig` (`isSafeConfig_sound`):** Decidable rational-valued predicate checking all safety invariants, exported to `safe-params.json` for `kleros-elenchus-kit`.

## Quick Start

```bash
lake build
lake exe elenchus-tests
lake exe elenchus-export
```
