-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.MarginalZ
public import WeakExchange.JointSeaSplit
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState

namespace Marginal
variable {d : Dim} {L n : ℕ} [NeZero L] {Z : Perturbation d} {J C₀ ε : ℝ}
variable {I B : Region d L}

open Finset in
lemma variable_mass (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (A : SetOfSites d L)
    (ψ : Vec d L) (hp : ψ ∈ projectedSpace (V d L)) :
    (∑ S : SetOfSites d L, if Disjoint S A then 0 else |expect (Z.term S) ψ|) ≤
      shortFactor d C₀ * J * (∑ x ∈ expandTwo (d := d) A, vacancyMean (d := d) ψ x) +
      ε * J * A.card * ‖ψ‖^2 := by
  let E := expandTwo (d := d) A
  let f (S : SetOfSites d L) := onorm (d := d) (Z.first S)
  let g (S : SetOfSites d L) := onorm (d := d) (Z.rest S)
  have hs := short_sum A E f (vacancyMean (d := d) ψ) (shortFactor d C₀ * J)
    (fun _ => norm_nonneg _) (vacancy_nonneg ψ)
    (by
      intro S hS hn
      obtain ⟨x,hx,ha⟩ := not_disjoint_iff.mp hS
      have hne : Z.first S ≠ 0 := fun hz => hn (by simp [f,onorm,hz])
      exact fun y hy => mem_biUnion.mpr ⟨x,ha,first_local hA hL ht S hne hx hy⟩)
    (fun x _ => short_moment hA hL ht hj hc x)
  have htail := touch_sum A g (ε*J) (fun _ => norm_nonneg _) (fun x _ => tail_moment hA hL ht x)
  refine le_trans ?_ (add_le_add hs (mul_le_mul_of_nonneg_right htail (sq_nonneg _)))
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  split
  · simp
  have hS := (hA.2.2 L hL ht).1 S
  have hx := cost_vacancy (d := d) S (Z.first S) hS.1 hS.2.2.2.2.2 ψ hp
  have hy := unit_cost (d := d) (Z.rest S) ψ
  rw [Perturbation.term,HubbardCoexistence.expect,LinearMap.add_apply,inner_add_right,Complex.add_re]
  exact (abs_add_le _ _).trans (add_le_add hx hy)


def vacancyTotal (A : Region d L) (φ : Recorded d L n) :=
  ∑ i, ∑ x ∈ A, vacancyMean (d := d) (φ.ψ i) x

theorem recorded_charge (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (φ : Recorded d L n) (A : Region d L) :
    let R := polaronR d (4/J)
    R^2 * (∑ i, touchZ Z A (φ.ψ i)) ≤
      shortFactor d C₀ / R^d.toNat * vacancyTotal (expandTwo (d := d) A) φ +
      ε * vol d R A := by
  intro R
  have he : R^2 * J = (R^d.toNat)⁻¹ := Absorb.polaronR_sq_mul_exchange d hj
  have hb (i : Fin n) : touchZ Z A (φ.ψ i) ≤ (shortFactor d C₀ * J *
      (∑ x ∈ expandTwo (d := d) A, vacancyMean (d := d) (φ.ψ i) x) +
        ε * J * A.card * ‖φ.ψ i‖^2) := by
    refine le_trans ?_ (variable_mass hA hL ht hj hc A (φ.ψ i) (φ.projected i))
    refine Finset.sum_le_sum fun S _ => ?_
    split <;> [exact le_rfl;exact le_abs_self _]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,φ.unit,mul_one] at hs
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg R)).trans_eq ?_
  unfold vacancyTotal vol
  simp only [div_eq_mul_inv,← he]
  ring

open WeakExchange.GluePrice

def Gap (r : ℕ) (I B : Region d L) : Prop :=
  ∀ x ∈ I, ∀ y ∈ B, r < (torusGraph d.toNat L).dist x y

lemma gap_of_separated {R w : ℝ} {r : ℕ} (hr : (r:ℝ) ≤ R) (hR : 0 < R)
    (hw : 0 ≤ w) (hL : 1 < L) (hs : Separated R w I B) : Gap (d := d) r I B := by
  intro x hx y hy
  by_contra! hn
  have hxy : (torusMaxDist x y : ℝ)/R ≤ 1 :=
    (div_le_one hR).mpr ((Nat.cast_le.mpr (maxdist_of_graph (d := d) hL hn)).trans hr)
  have he := (abs_le.mp ((abs_rescaledDist_sub_le hR B x y).trans hxy)).2
  rw [rescaledDist_eq_zero_of_mem _ hy] at he
  have h := hs x
  rw [rescaledDist_eq_zero_of_mem _ hx] at h
  linarith

omit [NeZero L] in
lemma gap_disjoint {r : ℕ} (hs : Gap (d := d) r I B) : Disjoint I B := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simpa using hs x hx x hy

theorem separate_terms (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hs : Gap (d := d) Z.range I B) (ψ : Vec d L) :
    Spin.localZ Z Finset.univ ψ =
      Spin.localZ Z I ψ + Spin.localZ Z B ψ + touchZ Z (layer I B) ψ := by
  have hm : layer I B = (I ∪ B)ᶜ := by ext x; simp
  rw [hm,← perturbation_cut Z (I ∪ B) ψ]
  congr 1
  have he (T : SetOfSites d L) :
      Spin.localZ Z T ψ = ∑ S : SetOfSites d L, if S ⊆ T then expect (Z.term S) ψ else 0 := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun S : SetOfSites d L => S ⊆ T) =
      T.powerset by ext; simp]
    rfl
  rw [he,he,he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hz : Z.term S = 0
  · simp [hz,expect]
  have hd := gap_disjoint hs
  by_cases hsi : S ⊆ I
  · have hn : ¬ S ⊆ B := by
      obtain ⟨x,hx⟩ := term_nonempty_of_ne_zero hA hL ht hz
      exact fun h => Finset.disjoint_left.mp hd (hsi hx) (h hx)
    have hsU : S ⊆ I ∪ B := hsi.trans Finset.subset_union_left
    simp [hsi,hn,hsU]
  by_cases hsb : S ⊆ B
  · have hn : S ⊆ I ∪ B := hsb.trans Finset.subset_union_right
    simp [hsb,hsi,hn]
  have hn : ¬ S ⊆ I ∪ B := by
    intro hm'
    obtain ⟨x,hx,hxb⟩ := Finset.not_subset.mp hsb
    obtain ⟨y,hy,hyi⟩ := Finset.not_subset.mp hsi
    exact not_lt.mpr (supported_distance (term_range hA hL ht S hz) hx hy)
      (hs x ((Finset.mem_union.mp (hm' hx)).resolve_right hxb)
        y ((Finset.mem_union.mp (hm' hy)).resolve_left hyi))
  simp [hsi,hsb,hn]

lemma layer_volume {r : ℕ} (hs : Gap (d := d) r I B) (R : ℝ) :
    vol d R (Finset.univ : Region d L) = vol d R I + vol d R B + vol d R (layer I B) := by
  have he : layer I B = (I ∪ B)ᶜ := by ext x; simp
  rw [he,vol,vol,vol,vol,← add_div,← add_div,← Nat.cast_add,
    ← Finset.card_union_of_disjoint (gap_disjoint hs),← Nat.cast_add,
    Finset.card_add_card_compl,Finset.card_univ]

end Marginal

end FixedU
