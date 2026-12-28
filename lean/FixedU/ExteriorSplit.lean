-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LocalExchange
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J C₀ ε : ℝ}

/-- Every connected support reaching the filled part stays inside E.
The width of the intervening collar will imply this geometric condition. -/
def Protected (r : ℕ) (F E : SetOfSites d L) : Prop :=
  ∀ S, Perturbation.Supported (d := d) r S → ¬ Disjoint S F → S ⊆ E

lemma protected_by_collar {r : ℕ} {E Y : SetOfSites d L}
    (hc : Spin.edgeStrip (d := d) r E ⊆ Y) : Protected (d := d) r (E \ Y) E := by
  intro S hs hn y hy
  obtain ⟨x,hx,hxe⟩ := Finset.not_disjoint_iff.mp hn
  obtain ⟨he,hny⟩ := Finset.mem_sdiff.mp hxe
  by_contra h
  exact hny (hc (Finset.mem_filter.mpr ⟨he,y,h,supported_distance hs hx hy⟩))

lemma touching_split (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (E Y : SetOfSites d L)
    (hs : Protected (d := d) Z.range (E \ Y) E) (ψ : Vec d L) :
    touchZ Z E ψ = Spin.localZ Z (E \ Y) ψ + touchZ Z (E ∩ Y) ψ := by
  have he : Spin.localZ Z (E \ Y) ψ =
      ∑ S : SetOfSites d L, if S ⊆ E \ Y then expect (Z.term S) ψ else 0 := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun S : SetOfSites d L => S ⊆ E \ Y) =
      (E \ Y).powerset by ext; simp]
    rfl
  rw [he,touchZ,touchZ,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hz : Z.term S = 0
  · simp [hz,expect]
  have hsu := term_range hA hL ht S hz
  have hne := term_nonempty_of_ne_zero hA hL ht hz
  by_cases hdis : Disjoint S E
  · have hn : ¬ S ⊆ E \ Y := by
      obtain ⟨x,hx⟩ := hne
      exact fun h => Finset.disjoint_left.mp hdis hx (Finset.mem_sdiff.mp (h hx)).1
    have ht' : Disjoint S (E ∩ Y) := hdis.mono_right Finset.inter_subset_left
    rw [ite_eq_left hdis,ite_eq_left ht',ite_eq_right hn,add_zero]
  rw [ite_eq_right hdis]
  by_cases hm : Disjoint S (E ∩ Y)
  · obtain ⟨z,hzS,hzE⟩ := Finset.not_disjoint_iff.mp hdis
    have hnot : ¬Disjoint S (E \ Y) := Finset.not_disjoint_iff.mpr
      ⟨z,hzS,Finset.mem_sdiff.mpr ⟨hzE,fun hy => Finset.disjoint_left.mp hm hzS
        (Finset.mem_inter.mpr ⟨hzE,hy⟩)⟩⟩
    have hsub := hs S hsu hnot
    have h : S ⊆ E \ Y := fun x hx => Finset.mem_sdiff.mpr ⟨hsub hx,
      fun hy => Finset.disjoint_left.mp hm hx (Finset.mem_inter.mpr ⟨hsub hx,hy⟩)⟩
    rw [ite_eq_left hm,ite_eq_left h,add_zero]
  · obtain ⟨x,hx,hxy⟩ := Finset.not_disjoint_iff.mp hm
    have h : ¬ S ⊆ E \ Y := fun hsub => (Finset.mem_sdiff.mp (hsub hx)).2
      (Finset.mem_inter.mp hxy).2
    rw [ite_eq_right hm,ite_eq_right h,zero_add]

theorem exterior_change (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (E Y : SetOfSites d L)
    (hs : Protected (d := d) Z.range (E \ Y) E) {ψ : Vec d L}
    (hp : ψ ∈ projectedSpace (V d L)) (h1 : ‖ψ‖ = 1) :
    let R := polaronR d (4/J)
    R^2 * |touchZ Z E ψ - Spin.localZ Z (E \ Y) ψ| ≤
      shortFactor d C₀ * R^(-d.toReal) *
        (∑ x ∈ expandTwo (d := d) (E ∩ Y), vacancyMean (d := d) ψ x) +
      ε * (R^(-d.toReal) * (E ∩ Y).card) := by
  intro R
  rw [touching_split hA hL ht E Y hs,add_sub_cancel_left]
  refine le_trans ?_ (zbound hA hL ht hj hc (E ∩ Y) ψ hp h1)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold touchZ
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  split <;> simp

end FixedU
