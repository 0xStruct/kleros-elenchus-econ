/-
Copyright (c) 2026 0xStruct / Kleros Elenchus. All rights reserved.
Released under Apache 2.0 license.
-/
import KlerosElenchus.Equilibria

namespace KlerosElenchus

/-- Minimum per-juror bribe required to compensate a rational Tier-0 juror
for forfeiting honest verification utility and risking Tier-1 appeal slashing. -/
def perJurorBribeFloor (cfg : CourtConfig) : Rat :=
  verifyJurorUtility cfg - lazyJurorUtility cfg 1

/-- Minimum total bribery budget across a majority (`floor(n/2) + 1`) of Tier-0 jurors. -/
def minPanelBribeCost (cfg : CourtConfig) : Rat :=
  ((majorityThreshold cfg.panelSize : Int) : Rat) * perJurorBribeFloor cfg

theorem perJurorBribeFloor_eq (cfg : CourtConfig) :
    perJurorBribeFloor cfg =
      cfg.appealProb * (cfg.tier0Fee + slashAmount cfg) - cfg.verifyCost := by
  unfold perJurorBribeFloor verifyJurorUtility lazyJurorUtility
  grind

theorem perJurorBribeFloor_pos (cfg : CourtConfig) (h : ValidConfig cfg)
    (hThresh : cfg.verifyCost < cfg.appealProb * slashAmount cfg) :
    0 < perJurorBribeFloor cfg := by
  rw [perJurorBribeFloor_eq]
  have hf0 : 0 < cfg.appealProb * cfg.tier0Fee := Rat.mul_pos h.appealProb_pos h.tier0Fee_pos
  grind

/-- Any per-juror bribe that strictly induces a rational Tier-0 juror to defect
must exceed `perJurorBribeFloor cfg`. -/
theorem bribe_incentive_lower_bound (cfg : CourtConfig) (bribePerJuror : Rat)
    (hDefect : verifyJurorUtility cfg < lazyJurorUtility cfg 1 + bribePerJuror) :
    perJurorBribeFloor cfg < bribePerJuror := by
  unfold perJurorBribeFloor
  grind

/-- **Theorem 4 (p + epsilon Bribery Cost Lower Bound):**
If an attacker bribes `k >= majorityThreshold cfg.panelSize` jurors, offering each
strictly more than `perJurorBribeFloor cfg`, then the total bribery budget
strictly exceeds `minPanelBribeCost cfg`. -/
theorem bribery_cost_lower_bound
    (cfg : CourtConfig) (h : ValidConfig cfg)
    (hThresh : cfg.verifyCost < cfg.appealProb * slashAmount cfg)
    (k : Nat) (hk : majorityThreshold cfg.panelSize ≤ k)
    (bribePerJuror : Rat)
    (hDefect : verifyJurorUtility cfg < lazyJurorUtility cfg 1 + bribePerJuror) :
    minPanelBribeCost cfg < ((k : Int) : Rat) * bribePerJuror := by
  have hFloorPos : 0 < perJurorBribeFloor cfg := perJurorBribeFloor_pos cfg h hThresh
  have hBribeGt : perJurorBribeFloor cfg < bribePerJuror :=
    bribe_incentive_lower_bound cfg bribePerJuror hDefect
  have hmPos : 0 < majorityThreshold cfg.panelSize := majorityThreshold_pos cfg.panelSize
  have hmRatPos : (0 : Rat) < ((majorityThreshold cfg.panelSize : Int) : Rat) := by
    exact_mod_cast hmPos
  have hkRatLe : ((majorityThreshold cfg.panelSize : Int) : Rat) ≤ ((k : Int) : Rat) := by
    exact_mod_cast hk
  have hBribePos : 0 < bribePerJuror := Trans.trans hFloorPos hBribeGt
  have hStep1 :
      ((majorityThreshold cfg.panelSize : Int) : Rat) * perJurorBribeFloor cfg <
      ((majorityThreshold cfg.panelSize : Int) : Rat) * bribePerJuror := by
    exact Rat.mul_lt_mul_of_pos_left hBribeGt hmRatPos
  have hStep2 :
      ((majorityThreshold cfg.panelSize : Int) : Rat) * bribePerJuror ≤
      ((k : Int) : Rat) * bribePerJuror := by
    exact Rat.mul_le_mul_of_nonneg_right hkRatLe (Rat.le_of_lt hBribePos)
  unfold minPanelBribeCost
  grind

/-- Corollary: when `cfg.bounty <= minPanelBribeCost cfg`, any successful majority
bribery attack costs strictly more than the bounty `B` (unprofitable). -/
theorem bribery_unprofitable
    (cfg : CourtConfig) (h : ValidConfig cfg)
    (hThresh : cfg.verifyCost < cfg.appealProb * slashAmount cfg)
    (hBounty : cfg.bounty ≤ minPanelBribeCost cfg)
    (k : Nat) (hk : majorityThreshold cfg.panelSize ≤ k)
    (bribePerJuror : Rat)
    (hDefect : verifyJurorUtility cfg < lazyJurorUtility cfg 1 + bribePerJuror) :
    cfg.bounty < ((k : Int) : Rat) * bribePerJuror := by
  have hLower := bribery_cost_lower_bound cfg h hThresh k hk bribePerJuror hDefect
  grind

end KlerosElenchus
