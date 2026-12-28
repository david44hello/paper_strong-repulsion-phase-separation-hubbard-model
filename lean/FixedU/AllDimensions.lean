-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.FromRows
public import FixedU.GainZero
public import FixedU.GainFive
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open SquareTJ SquareTJ.Statements2D SquareTJ.Large31

/-- The physical comparison at the one exponent needed by the contour proof. -/
theorem square_gain : PositiveGain alphaMin2D :=
  gain_of_internal (internal_of_endpoints
    (endpoints_of_directional (directional_of_two row_zero_verified row_rem_verified)))

/-- Joining for fixed sectors on the planar grids used by the measurements. -/
theorem square_join (C₀ : ℝ) (hc : 0 ≤ C₀) : PlanarZ.DyadicJoin C₀ alphaMin2D (1/100) := by
  have hα : alphaMin2D < 1/(Real.pi-1) := by
    rw [lt_div_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi - 1)]
    unfold alphaMin2D
    linarith only [Real.pi_lt_d4]
  exact Marginal.WideCost.join_from_strips (by norm_num) le_rfl hc
    (Marginal.WideCost.strips hα (by norm_num) le_rfl
      (Crude55.prop_5_5_physical_of_grad_singlets_and_theorem_3_1 CrudeGrad.gradient
        CrudeSinglet.singletBound square_gain))

/-- Proposition 3.6 for all admissible perturbations in both dimensions. -/
theorem leafZ (d : Dim) : LeafLawZ d := by
  cases d
  · exact leaf_from_planar (c₀ := 1/100) (by norm_num) le_rfl le_rfl
      (by norm_num [alphaMax2D, alphaMin2D, HubbardPlane.alpha2]) square_gain square_join
  · exact Flex.cubic_leaf

/-- The two Hubbard assertions and the projected model at fixed exchange. -/
theorem fixed_large_repulsion (d : Dim) : EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  from_rows row_zero_verified row_rem_verified d

/-- Theorem 1.1, with a common slope throughout the density interval. -/
theorem energy (d : Dim) : EnergyLaw d :=
  (fixed_large_repulsion d).1

/-- Theorem 1.3, with a common translation for the cubes of each division. -/
theorem spatial_separation (d : Dim) : SpaceLaw d :=
  (fixed_large_repulsion d).2.1

/-- Theorem 1.4, exact affinity in the perturbed projected model. -/
theorem stable_affinity (d : Dim) : StableLaw d :=
  (fixed_large_repulsion d).2.2

/-- The estimate holds for every positive deficit, including an interval
reduced to its left endpoint or the empty interval. -/
theorem energy_all_deficits (d : Dim) (ν : ℝ) (hn : 0 < ν) :
    ∃ m : ℝ → ℝ, Tendsto (fun U => m U * polaronR d U ^ 2) atTop (𝓝 (kappaConst d)) ∧
    ∀ᶠ U : ℝ in atTop, HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) (edge d U ν),
        |hubEnergy d U δ - m U * δ| ≤ tolerance U :=
  energy_positive_deficit d (energy d) ν hn

end FixedU
