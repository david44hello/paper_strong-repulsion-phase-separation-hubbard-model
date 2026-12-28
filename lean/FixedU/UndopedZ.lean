-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SlopeZ
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {J ε C₀ : ℝ} {Z : Perturbation d}

/-- The undoped reference energy changes by at most ε in exchange units.
No term of the short part acts on a filled projected sector. -/
theorem background_close (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    |-rawEZ Z J C₀ ε 0 / J - exchangeDensity d.toNat| ≤ ε := by
  have ht := hasLimit_rawZ hA hj hc he 0 ⟨le_rfl,zero_le_one⟩ side (fun _ => 0)
    (fun n => ⟨side_size n,Nat.zero_le _⟩) side_top (by
      simp only [holeDensity,Nat.cast_zero,zero_div]
      exact tendsto_const_nhds)
  have hb := (exchange_density_tendsto d.toNat (by cases d <;> decide)).1
  refine le_of_tendsto ((ht.neg.div_const J).sub hb).abs ?_
  filter_upwards [side_top.eventually_gt_atTop (2*Z.range)] with n hn
  let L := side n
  let N := (torusSites d L:ℝ)
  let a := undopedMax (torusGraph d.toNat L)
  have hn0 : 0 < N := torusSites_pos_real d
  have h := ground_change hA hj hc hn (side_size n) (Nat.zero_le _)
  rw [CellMeas.torusF_zero_eq_neg_mul_undopedMax d L (4/J) (by positivity),
    exchange_of_inverse,Nat.cast_zero,mul_zero,zero_add] at h
  change |-(rawZ Z J L 0) / J - a / (L:ℝ)^d.toNat| ≤ ε
  rw [← Nat.cast_pow]
  change |-(rawZ Z J L 0) / J - a / N| ≤ ε
  have hdiff : -(rawZ Z J L 0)/J - a/N =
      -(Z.F J L 0 - -J*a) / (J*N) := by
    rw [rawZ_eq]
    change -(Z.F J L 0 / N) / J - _ = _
    field_simp
    ring
  rw [hdiff,abs_div,abs_neg,abs_of_pos (mul_pos hj hn0),div_le_iff₀ (mul_pos hj hn0),← mul_assoc]
  rw [neg_mul]
  exact h

theorem exchange_data (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    ∃ aZ, Spin.ExchangeLimit Z J aZ ∧ |aZ - exchangeDensity d.toNat| ≤ ε :=
  ⟨_,exchange_limit hA hj hc he,background_close hA hj hc he⟩

end FixedU
