-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SurfaceMinimum
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L h n : ℕ} [NeZero L] {J m aZ x η : ℝ} {e : ℝ → ℝ}
    {g : TJConf (V d L) → ℝ} {ψ : Vec d L} {Z : Perturbation d}

def levelCost (Z : Perturbation d) (J m aZ : ℝ) (L : ℕ) [NeZero L] (h : ℕ) :=
  canonicalCost Z J m L h / J + shiftCost Z J aZ L

lemma level_lower (hj : 0 < J) (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (Z : Perturbation d)
    (m aZ : ℝ) (hh : h ≤ torusSites d L) (hp : ψ ∈ sectorP d L h) :
    let R := polaronR d (4/J)
    levelCost Z J m aZ L h * vol d R (Finset.univ : Region d L) * ‖ψ‖^2 ≤
      localGrandZ Z aZ R m Finset.univ g ψ := by
  intro R
  have hN := torusSites_pos_real d (L := L)
  have hl : canonicalCost Z J m L h * ‖ψ‖^2 ≤ grandZ Z J m h ψ / torusSites d L := by
    rw [le_div_iff₀ hN,mul_right_comm]
    exact canonical_le_grand Z J m hp
  rw [scaled_cost hj ht hg hh hp,levelCost]
  have hh' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl hj.le)
    (scaled_positive hj d L).le
  unfold R
  simp only [div_eq_mul_inv] at hh' ⊢
  linarith only [hh']

def MinimizingLevel (Z : Perturbation d) (J m : ℝ) (L h : ℕ) :=
  h ≤ torusSites d L ∧ ∀ k ≤ torusSites d L, canonicalCost Z J m L h ≤ canonicalCost Z J m L k

lemma minimizing_level (Z : Perturbation d) (J m : ℝ) (L : ℕ) :
    ∃ h, MinimizingLevel Z J m L h := by
  obtain ⟨h,hh,hmin⟩ := Finset.exists_min_image (Finset.range (torusSites d L + 1))
    (canonicalCost Z J m L) (Finset.nonempty_range_iff.mpr (by omega))
  exact ⟨h,Nat.le_of_lt_succ (Finset.mem_range.mp hh),
    fun k hk => hmin k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩

lemma minimum_lower (hj : 0 < J) (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (aZ : ℝ)
    (hm : MinimizingLevel Z J m L h) (hp : ψ ∈ projectedSpace (V d L)) :
    let R := polaronR d (4/J)
    levelCost Z J m aZ L h * vol d R (Finset.univ : Region d L) * ‖ψ‖^2 ≤
      surfaceZ Z aZ R m Finset.univ g ψ := by
  intro R
  rw [surface_torus ht,← dephase_grand Z aZ R m Finset.univ hg hp,
    ← dephase_norm ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : i.val ≤ torusSites d L := Nat.le_of_lt_succ i.isLt
  have he : levelCost Z J m aZ L h ≤ levelCost Z J m aZ L i :=
    add_le_add (div_le_div_of_nonneg_right (hm.2 _ hi) hj.le) le_rfl
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (scaled_positive hj d L).le) (sq_nonneg _)).trans
      (level_lower hj ht hg Z m aZ hi (dephase_sector hp i))

theorem minimum_at_level (hj : 0 < J) (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (aZ : ℝ)
    (hm : MinimizingLevel Z J m L h) :
    MinimumAt Z aZ (polaronR d (4/J)) m (-levelCost Z J m aZ L h) g := by
  obtain ⟨φ,hφ,hu,he⟩ := canonical_ground hj ht hg Z aZ m hm.1
  unfold MinimumAt
  rw [neg_neg]
  refine ⟨⟨φ,⟨hφ.1,hu⟩,he⟩,?_⟩
  rintro _ ⟨ψ,⟨hp,h1⟩,rfl⟩
  simpa only [h1,one_pow,mul_one] using minimum_lower hj ht hg aZ hm hp

theorem minimum_recorded (hj : 0 < J) (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (aZ : ℝ)
    (hm : MinimizingLevel Z J m L h) (f : Recorded d L n) :
    let R := polaronR d (4/J)
    levelCost Z J m aZ L h * vol d R (Finset.univ : Region d L) ≤
      surfaceRecorded Z aZ R m Finset.univ g f := by
  intro R
  simpa only [surfaceRecorded,← Finset.mul_sum,f.unit,mul_one] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => minimum_lower hj ht hg aZ hm (f.projected i))

end FixedU
