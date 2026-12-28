-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Main
public import FixedU.CubicPackage
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface

/-- The three-dimensional instances of Theorems 1.1, 1.3 and 1.4. -/
theorem hubbard_energy_cubic : EnergyLaw .d3 :=
  hubbard_energy .d3 Flex.cubic_leaf

theorem hubbard_space_cubic : SpaceLaw .d3 :=
  hubbard_space .d3 Flex.cubic_leaf

theorem projected_affinity_cubic : StableLaw .d3 :=
  projected_affinity .d3 Flex.cubic_leaf

theorem energy_positive_deficit_cubic (ν : ℝ) (hn : 0 < ν) :
    ∃ m : ℝ → ℝ, Tendsto (fun U => m U * polaronR .d3 U ^ 2) atTop (𝓝 (kappaConst .d3)) ∧
    ∀ᶠ U : ℝ in atTop, HasLimit .d3 (hubExcess .d3 U) (hubEnergy .d3 U) ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) (edge .d3 U ν),
        |hubEnergy .d3 U δ - m U * δ| ≤ tolerance U := by
  exact energy_positive_deficit .d3 hubbard_energy_cubic ν hn

end FixedU
