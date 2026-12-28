-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CompareTrial
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

variable {d : Dim} {L : ℕ} [NeZero L] {I B : Region d L}

def fringe (A : Region d L) :=
  (boundary d L A).biUnion fun e => insert e.2 ((torusGraph d.toNat L).neighborFinset e.2)

theorem expandTwo_subset (A : Region d L) :
    expandTwo (d := d) A ⊆ A ∪ fringe (d := d) A := by
  intro x hx
  by_cases ha : x ∈ A
  · exact Finset.mem_union_left _ ha
  apply Finset.mem_union_right
  obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
  have he {u v : V d L} (hu : u ∈ A) (hv : v ∉ A) (hadj : (torusGraph d.toNat L).Adj u v) :
      (u,v) ∈ boundary d L A := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hu,Finset.mem_compl.mpr hv⟩,hadj⟩
  rcases Finset.mem_insert.mp hxy with rfl|h
  · exact (ha hy).elim
  rcases Finset.mem_union.mp h with h|h
  · exact Finset.mem_biUnion.mpr ⟨(y,x),he hy ha (by simpa using h),Finset.mem_insert_self _ _⟩
  obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp h
  by_cases hz' : z ∈ A
  · exact Finset.mem_biUnion.mpr ⟨(z,x),he hz' ha (by simpa using hx),Finset.mem_insert_self _ _⟩
  exact Finset.mem_biUnion.mpr ⟨(y,z),he hy hz' (by simpa using hz),Finset.mem_insert_of_mem hx⟩

lemma fringe_size (A : Region d L) :
    (fringe (d := d) A).card ≤ (2*d.toNat+1) * (boundary d L A).card := by
  apply Finset.card_biUnion_le.trans
  refine (Finset.sum_le_sum (g := fun _ => 2*d.toNat+1) fun e _ =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (torus_degree_cap d L e.2) 1)).trans_eq ?_
  rw [Finset.sum_const,smul_eq_mul,mul_comm]

lemma layer_boundary (I B : Region d L) :
    (boundary d L (layer I B)).card ≤ (boundary d L I).card + (boundary d L B).card := by
  have he : layer I B = (I ∪ B)ᶜ := by ext x; simp
  rw [he,boundary_compl]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro e h
  simp only [boundary,Finset.mem_filter,Finset.mem_product,Finset.mem_compl,Finset.mem_union] at *
  tauto

theorem layer_holes {H : Type} [NormedAddCommGroup H]
    (F : TJConf (V d L) → H) (hf : nsq F = 1) (I B : Region d L) :
    occupation d (expandTwo (d := d) (layer I B)) F ≤
    occupation d (layer I B) F + ((2*d.toNat+1:ℕ):ℝ) *
      ((boundary d L I).card + ((boundary d L B).card:ℝ)) := by
  let A := layer I B
  let C : ℝ := ((2*d.toNat+1:ℕ):ℝ) * ((boundary d L I).card + ((boundary d L B).card:ℝ))
  have he : ((fringe (d := d) A).card:ℝ) ≤ C := by
    unfold C
    exact_mod_cast (fringe_size (d := d) A).trans
      (Nat.mul_le_mul_left _ (layer_boundary (d := d) I B))
  have hb (η : TJConf (V d L)) :
      (holes η ∩ expandTwo (d := d) A).card ≤ (holes η ∩ A).card + (fringe (d := d) A).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro x hx
    obtain ⟨hh,hm⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp (expandTwo_subset (d := d) A hm) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hh,h⟩)
    · exact Finset.mem_union_right _ h
  change _ ≤ _ + C
  have hm : C = ∑ η, C * ‖F η‖^2 := by rw [← Finset.mul_sum,← nsq,hf,mul_one]
  rw [hm,occupation,occupation,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (show ((holes η ∩ expandTwo (d := d) A).card:ℝ) ≤
    (holes η ∩ A).card + ((fringe (d := d) A).card:ℝ) by exact_mod_cast hb η).trans
      (add_le_add le_rfl he)

end Marginal

end FixedU
