-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LevelMinimum
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L h n : ℕ} [NeZero L] {J m aZ x η : ℝ} {e : ℝ → ℝ}
    {g : TJConf (V d L) → ℝ} {Z : Perturbation d}

/-- The finite-volume pressure of Section 4 is taken over the entire
projected space. The near-minimizer can be chosen in a single sector,
with its hole density approaching the point of support from below. -/
theorem reference_states (hj : 0 < J) (ha : Spin.ExchangeLimit Z J aZ)
    (he : HasLimit d (Z.excess J) e) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hs : Supports e x m) (hη : 0 < η) :
    let R := polaronR d (4/J)
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∃ pL : ℝ, |pL - pressure e x m / J| ≤ η ∧
    ∃ k ≤ torusSites d L, holeDensity d L k ≤ x ∧ x-η ≤ holeDensity d L k ∧
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
      MinimumAt Z aZ R m pL g ∧
      (∀ n : ℕ, ∀ f : Recorded d L n, (-pL) * vol d R (Finset.univ : Region d L) ≤
        surfaceRecorded Z aZ R m Finset.univ g f) ∧
      ∃ φ ∈ sectorP d L k, ‖φ‖ = 1 ∧
        surfaceZ Z aZ R m Finset.univ g φ ≤ (-pL+η)*vol d R (Finset.univ : Region d L) := by
  intro R
  have ht : 0 < η/2*J := by positivity
  filter_upwards [ha _ (half_pos hη),canonical_lower he hs ht,
    canonical_trial he hx m (lt_min hη ht)] with L hshift hlo hup
  intro inst hL
  obtain ⟨k,hk,hk1,hk2,hk3⟩ := hup hL
  obtain ⟨h,hm⟩ := minimizing_level Z J m L
  have h1 := (le_div_iff₀ hj).mpr (show (-pressure e x m / J - η/2)*J ≤
      canonicalCost Z J m L h by
    rw [sub_mul,div_mul_cancel₀ _ hj.ne']
    exact hlo hL _ hm.1)
  have h2 : canonicalCost Z J m L k / J ≤ -pressure e x m / J + η/2 := by
    rw [div_le_iff₀ hj,add_mul,div_mul_cancel₀ _ hj.ne']
    exact hk3.trans (add_le_add le_rfl (min_le_right _ _))
  have h3 := div_le_div_of_nonneg_right (hm.2 k hk) hj.le
  have h4 : |shiftCost Z J aZ L| ≤ η/2 := by
    rw [shiftCost,abs_sub_comm]
    exact hshift hL
  refine ⟨-levelCost Z J m aZ L h,?_,k,hk,hk1,?_,?_⟩
  · rw [levelCost,abs_le]
    rw [neg_div] at h1 h2
    constructor <;> linarith only [h1,h2,h3,(abs_le.mp h4).1,(abs_le.mp h4).2]
  · exact (sub_le_sub_left (min_le_left _ _) _).trans hk2
  intro g hg
  refine ⟨minimum_at_level hj hL hg aZ hm,?_,?_⟩
  · intro n f
    rw [neg_neg]
    exact minimum_recorded hj hL hg aZ hm f
  obtain ⟨φ,hφ,hφ1,hφc⟩ := canonical_ground hj hL hg Z aZ m hk
  refine ⟨φ,hφ,hφ1,?_⟩
  rw [hφc,neg_neg,levelCost]
  exact mul_le_mul_of_nonneg_right (by linarith only [h1,h2]) (scaled_positive hj d L).le

end FixedU
