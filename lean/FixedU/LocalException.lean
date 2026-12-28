-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RemovalGram
public import FixedU.CompareTrial
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

variable {d : Dim} {L n k : ℕ} [NeZero L] {J C₀ ε : ℝ} {Z : Perturbation d}
    {g : TJConf (V d L) → ℝ} {I U : Region d L}

lemma local_exception (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (φ : Recorded d L n) (ψ : Recorded d L k)
    (hm : complexReduced Uᶜ (amplitudes g φ.ψ) = complexReduced Uᶜ (amplitudes g ψ.ψ))
    (I : Region d L) :
    let R := polaronR d (4/J)
    R^2 * |(∑ i, Spin.localZ Z I (φ.ψ i)) - ∑ i, Spin.localZ Z I (ψ.ψ i)| ≤
      2 * (shortFactor d C₀ + ε) * vol d R U := by
  intro R
  have price {j : ℕ} (f : Recorded d L j) (S : Region d L) :
      |∑ i, expect (Z.term S) (f.ψ i)| ≤ onorm (d := d) (Z.term S) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => unit_cost (Z.term S) (f.ψ i)
    rw [← Finset.mul_sum,f.unit,mul_one] at h
    exact h
  have h := touch_sum U (fun S => onorm (d := d) (Z.term S)) ((shortFactor d C₀+ε)*J)
    (fun _ => norm_nonneg _) (fun x _ => term_moment hA hL ht hj hc x)
  have hb : |(∑ i, Spin.localZ Z I (φ.ψ i)) - ∑ i, Spin.localZ Z I (ψ.ψ i)| ≤
      2 * ((shortFactor d C₀+ε)*J * U.card) := by
    unfold Spin.localZ
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    conv => lhs; arg 1; rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    split
    · rename_i hd
      rw [preserve_z ht hg φ ψ hm Z (show S ⊆ Uᶜ from fun x hx =>
        Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hx)),sub_self,abs_zero,mul_zero]
    · rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (price φ S) (price ψ S))
  rw [vol,div_eq_mul_inv,← show R^2 * J = (R^d.toNat)⁻¹ from Absorb.polaronR_sq_mul_exchange d hj]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg R)).trans_eq (by ring)

end Marginal

end FixedU
