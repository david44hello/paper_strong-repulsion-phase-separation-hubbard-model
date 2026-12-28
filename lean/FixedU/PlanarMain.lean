-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CubicMain
public import FixedU.PlanarSurface
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange HubbardSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ

/-- In the square-lattice case the two pending estimates are stated on complex waves.
The first is the one-body estimate, and the second joins two fixed-sector inputs. -/
theorem leaf_from_planar {α c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 100)
    (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (hbody : PositiveGain α)
    (hjoin : ∀ C₀ : ℝ, 0 ≤ C₀ → DyadicJoin C₀ α c₀) : LeafLawZ .d2 :=
  planar_leaf hc₀ hc₀' hα hα_lt hbody
    (fun _ hc => surface_of_join hc hc₀ hα hα_lt hbody (hjoin _ hc))

/-- The three general headline assertions given only the remaining square-lattice
estimates. The three-dimensional specializations in CubicMain are unconditional. -/
theorem all_from_planar {α c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 100)
    (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (hbody : PositiveGain α)
    (hjoin : ∀ C₀ : ℝ, 0 ≤ C₀ → DyadicJoin C₀ α c₀) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d := by
  have hleaf : LeafLawZ d := by
    cases d
    · exact leaf_from_planar hc₀ hc₀' hα hα_lt hbody hjoin
    · exact Flex.cubic_leaf
  exact ⟨hubbard_energy d hleaf,hubbard_space d hleaf,projected_affinity d hleaf⟩

end FixedU
