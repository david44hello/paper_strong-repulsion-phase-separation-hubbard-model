-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.JointRead
public import FixedU.ZPackBounds
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface

namespace Spin

section Shares
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma part_le_share (A : Finset ι) (f : Finset ι → ℝ) (h : f ∅ = 0) :
    partValue A f ≤ (∑ x ∈ A, share f x) + crossingCost A f := by
  unfold share partValue crossingCost
  rw [Finset.sum_comm (s := A),← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hs : S ⊆ A
  · have he : (∑ x ∈ A, if x ∈ S then f S / S.card else 0) = f S := by
      refine Eq.trans ?_ (split_share S f h)
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ite_eq_right (fun hm => hx (hs hm))
    simp [he,hs,crossing]
  by_cases hd : Disjoint S A
  · have he : (∑ x ∈ A, if x ∈ S then f S / S.card else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => ite_eq_right (fun hm => Finset.disjoint_left.mp hd hm hx)
    simp [he,hs,crossing,hd]
  have hp : |∑ x ∈ A, if x ∈ S then f S / S.card else 0| ≤ |f S| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [abs_ite,abs_zero,abs_div,Nat.abs_cast]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by split <;> positivity)).trans_eq ?_
    exact split_share S (fun T => |f T|) (by simp [h])
  rw [ite_eq_right hs,ite_eq_left (show crossing A S from ⟨hd,hs⟩)]
  linarith only [(abs_le.mp hp).1]

end Shares

variable {d : Dim} {L : ℕ} [NeZero L] {J C₀ ε : ℝ} {Z : Perturbation d}
variable {ψ : Vec d L} {t : V d L} {g : Occupation d L → ℝ}

lemma projected_pull (t : V d L) (g : Occupation d L → ℝ) (hp : ψ ∈ projectedSpace (V d L)) :
    pull (shiftO (d := d) t) g ψ ∈ projectedSpace (V d L) := by
  intro X hX
  have hn : ¬NoDouble (X.map (shiftO (d := d) t).toEmbedding) := by
    intro hd
    apply hX
    intro x h
    exact hd (t+x) ⟨Finset.mem_map_of_mem _ h.1, Finset.mem_map_of_mem _ h.2⟩
  rw [pull_apply,hp _ hn,mul_zero]

theorem translate_projected (hg : shiftSigns (d := d) t g) (Z : Perturbation d) (J : ℝ)
    {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) (S : SetOfSites d L) :
    terms Z J (pull (shiftO (d := d) t) g ψ) S = terms Z J ψ (shiftS (d := d) t S) := by
  have he (p : Recipe d) :
      expect (compress (d := d) (localTerm p S)) (pull (shiftO (d := d) t) g ψ) =
      expect (compress (d := d) (localTerm p (shiftS (d := d) t S))) ψ := by
    rw [proj_expect _ (projected_pull t g hp),proj_expect _ hp]
    exact (translate_term hg p S).eval hg ψ
  unfold terms
  congr 1
  · simp only [Perturbation.term,expect_add (d := d),Perturbation.first,Perturbation.rest,he]
  have hpairs (x y : V d L) : shiftS (d := d) t {x,y} = {t+x,t+y} := by
    change Finset.map _ _ = _
    simp
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t) _)
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t) _)
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [add_left_app (d := d),← hpairs,Equiv.apply_eq_iff_eq,translate_bond hg]

def exposed (d : Dim) (A : Region d L) : Region d L :=
  (boundary d L A).image Prod.fst

lemma exits {A S : Region d L} {x y : ↥(S : Set (V d L))}
    (p : ((torusGraph d.toNat L).induce (S : Set (V d L))).Walk x y)
    (hx : x.val ∈ A) (hy : y.val ∉ A) : ¬ Disjoint S (exposed d A) := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y h p ih =>
    by_cases hz : z.val ∈ A
    · exact ih hz hy
    refine Finset.not_disjoint_iff.mpr ⟨x.val,x.property,?_⟩
    exact Finset.mem_image.mpr ⟨(x.val,z.val),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_compl.mpr hz⟩,h⟩,rfl⟩

lemma support_exposed (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L)
    {A S : SetOfSites d L} (h : crossing A S) (hn : terms Z J ψ S ≠ 0) :
    ¬ Disjoint S (exposed d A) := by
  obtain ⟨x,hx,hxa⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨y,hy,hya⟩ := Finset.not_subset.mp h.2
  by_cases ht' : Z.term S = 0
  · have hb : bondsAt J ψ S ≠ 0 := by
      change expect (Z.term S) ψ + bondsAt J ψ S ≠ 0 at hn
      simpa [ht',expect] using hn
    obtain ⟨a,b,hab,rfl⟩ := bonds_exist hb
    have hne : x ≠ y := by rintro rfl; exact hya hxa
    have hx' := hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    have hh : (torusGraph d.toNat L).Adj x y := by
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact hab | exact hab.symm | contradiction
    exact Finset.not_disjoint_iff.mpr ⟨x,hx',Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hxa,Finset.mem_compl.mpr hya⟩,hh⟩,rfl⟩⟩
  obtain ⟨p,_⟩ := (term_range hA hL ht S ht').2.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  exact exits (d := d) p hxa hya

lemma record_site_bound (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (ψ : Vec d L) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then |terms Z J ψ S| else 0) ≤
      (shortFactor d C₀ + ε + (2*d.toNat:ℕ) * 13) * J * ‖ψ‖^2 := by
  have hz := mul_le_mul_of_nonneg_right (term_moment hA hL ht hj hc x) (sq_nonneg ‖ψ‖)
  have hb := bonds_cost hj ψ x
  refine le_trans ?_ ((add_le_add hz hb).trans_eq (by unfold bondLimit; ring))
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · exact (abs_add_le _ _).trans (add_le_add (unit_cost (Z.term S) ψ) le_rfl)
  · simp

lemma record_crossing (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (ψ : Vec d L) (A : SetOfSites d L) :
    crossingCost A (terms Z J ψ) ≤
      (shortFactor d C₀ + ε + (2*d.toNat:ℕ) * 13) * J * ‖ψ‖^2 * (exposed d A).card := by
  apply le_trans _ (touch_sum (exposed d A) (fun S => |terms Z J ψ S|)
    _ (fun _ => abs_nonneg _) (fun x _ => record_site_bound hA hL ht hj hc ψ x))
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rename_i h
    by_cases hn : terms Z J ψ S = 0
    · simp [hn]
    · rw [ite_eq_right (support_exposed hA hL ht h hn)]
  · split <;> [exact le_rfl; exact abs_nonneg _]


end Spin

end FixedU
