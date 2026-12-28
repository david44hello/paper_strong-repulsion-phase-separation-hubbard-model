-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.UniformProof
public import FixedU.SpatialProof
public import FixedU.FromLeaf
public import FixedU.ThermoH
public import FixedU.ThermoZProof
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

theorem hubbard_limit (d : Dim) : LimitLaw d :=
  (eventually_gt_atTop (0 : ℝ)).mono (fun U hu => thermoH d U hu)

/-- Theorem 1.1 given the leaf estimate at the critical density. -/
theorem hubbard_energy (d : Dim) (hC : LeafLawZ d) : EnergyLaw d :=
  energy_of_reduction d (hubbard_limit d)
    (reduction_of_effective (effective_of_physical (BeforeCut.rotation_law d).physical))
    (stable_of_leaf d (thermoZ_proof d) hC)

/-- Corollary 1.2 for the actual thermodynamic limit. -/
theorem sharp_interval (d : Dim) : LimitLaw d ∧ EndpointLaw d := ⟨hubbard_limit d, endpoint d⟩

/-- Theorem 1.3 given the same leaf estimate as in the energy proof. -/
theorem hubbard_space (d : Dim) (hC : LeafLawZ d) : SpaceLaw d :=
  space_of_rotation_leaf d (BeforeCut.rotation_law d) hC

/-- Theorem 1.4 conditional only on the perturbed leaf estimate. -/
theorem projected_affinity (d : Dim) (hC : LeafLawZ d) : StableLaw d :=
  stable_of_leaf d (thermoZ_proof d) hC

/-- The same numerical assertion in the abstract for any positive deficit,
including the degenerate interval at one and empty intervals beyond it. -/
theorem energy_positive_deficit (d : Dim) (h : EnergyLaw d) (ν : ℝ) (hn : 0 < ν) :
    ∃ m : ℝ → ℝ, Tendsto (fun U => m U * polaronR d U ^ 2) atTop (𝓝 (kappaConst d)) ∧
    ∀ᶠ U : ℝ in atTop, HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) (edge d U ν),
        |hubEnergy d U δ - m U * δ| ≤ tolerance U := by
  obtain ⟨m,hm,ha⟩ := h (min ν (1/2)) (lt_min hn (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ⟨m,hm,?_⟩
  filter_upwards [ha,eventually_gt_atTop (0:ℝ)] with U hu hp
  refine ⟨hu.1,fun δ hδ => hu.2 δ ⟨hδ.1,hδ.2.trans ?_⟩⟩
  unfold edge cutoff exchangeJ
  have := HubbardSurface.Sec1.rhoStarConst_pos d
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) this.le) (by positivity)

end FixedU
