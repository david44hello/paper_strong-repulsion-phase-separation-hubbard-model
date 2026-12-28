-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CubeStrip
public import WeakExchange.Outside
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.Outside
variable {d : Dim} {L q r : ℕ} [NeZero L] {J b : ℝ}
    {S E Y : Region d L} {u : V d L → Kind} {ψ : Vec d L}

lemma void_zone (D : Grid d L q)
    (hf : ∀ X, ψ X ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (vacant (d := d) X))
    (E : Region d L) :
    Perturbation.noVacancy (d := d) (E \ nonVoidZone d L q u) ψ := by
  intro X hX x hx
  have hc := siteCorner_mem_corners (d := d) D.positive x
  have hm := mem_cube_siteCorner (d := d) D.positive x
  have hv : u (siteCorner (d := d) q x) = .void := by
    by_contra hne
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_filter.mpr ⟨hc,hne⟩,Finset.mem_biUnion.mpr
        ⟨_,Finset.mem_filter.mpr ⟨hc,by simp⟩,hm⟩⟩)
  by_contra! h
  have hfit := hf X hX _ hc
  rw [hv] at hfit
  exact Finset.disjoint_left.mp (D.void_empty hc hfit) hm
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h 0,h 1⟩)

def halo (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (T : Region d L) :=
  T.biUnion (enlargedCorners d L q 1)

lemma halo_card (hq : 0 < q) (hL : q ∣ L) (hS : S ⊆ corners d L q) :
    (halo d q S).card ≤ S.card * 3^d.toNat := by
  refine Finset.card_biUnion_le.trans ?_
  have hh := Finset.sum_le_sum (s := S) fun a ha => enlargedCorners_card_le hq hL 1 (hS ha)
  simpa only [Finset.sum_const,smul_eq_mul] using hh

lemma halo_corners (S : Region d L) (q : ℕ) : halo d q S ⊆ corners d L q := by
  intro a ha
  obtain ⟨_,_,hz⟩ := Finset.mem_biUnion.mp ha
  exact (Finset.mem_filter.mp hz).1

lemma halo_union (S : Region d L) (q : ℕ) :
    (halo d q S).biUnion (cube q) = S.biUnion (enlarged d L q) := by
  ext x
  simp only [halo,Finset.mem_biUnion,← enlargedRegion_one_eq,enlargedRegion]
  aesop

lemma two_near {x y : V d L} (hy : y ∈ twoStep (torusGraph d.toNat L) x) :
    torusMaxDist y x ≤ 2 := by
  simp only [twoStep,Finset.mem_insert,Finset.mem_union,Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset] at hy
  rcases hy with rfl|ha|⟨z,hz,ha⟩
  · simp
  · rw [Whitney.torusMaxDist_of_adj ha.symm]; decide
  · have ht := Whitney.torusMaxDist_triangle (d := d) y z x
    rw [Whitney.torusMaxDist_of_adj ha.symm,Whitney.torusMaxDist_of_adj hz.symm] at ht
    exact ht

lemma expand_cover (hq : 2 ≤ q) (hL : q ∣ L) (hS : S ⊆ corners d L q)
    (hcov : E ⊆ S.biUnion (cube q)) :
    expandTwo (d := d) E ⊆ S.biUnion (enlarged d L q) := by
  intro y hy
  obtain ⟨x,hx,hyx⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp (hcov hx)
  have hp : 0 < q := by omega
  have hc := siteCorner_mem_corners (d := d) hp y
  have hm := mem_cube_siteCorner (d := d) hp y
  have hh := Absorb.torusMaxDist_corners_le_of_mem_cube hp hL hc (hS ha) hm hxa
    (m := 1) (by rw [one_mul]; exact (two_near hyx).trans hq)
  rw [one_mul] at hh
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_filter.mpr ⟨hc,hh⟩,hm⟩⟩

lemma covered_grid (hq : 2 ≤ q) (hL : q ∣ L) (h4 : 4*q ≤ L) (hr : 1 ≤ r)
    (hrq : r ≤ q) (hc : Spin.edgeStrip (d := d) r E ⊆ Y)
    (hS : S ⊆ corners d L q) (hcov : E ∩ Y ⊆ S.biUnion (enlarged d L q))
    (hsub : S.biUnion (enlarged d L q) ⊆ Y) :
    (Spin.edgeStrip (d := d) r (E \ Y)).card ≤
      S.card * 3^d.toNat * (2*d.toNat*r*(3*q)^(d.toNat-1)) ∧
    (E ∩ Y).card ≤ S.card * (3*q)^d.toNat ∧
    expandTwo (d := d) (E ∩ Y) ⊆ (halo d q S).biUnion (enlarged d L q) := by
  have hp : 0 < q := by omega
  have hv : E ∩ Y ⊆ (halo d q S).biUnion (cube q) := by rw [halo_union]; exact hcov
  refine ⟨?_,?_,expand_cover hq hL (halo_corners S q) hv⟩
  · have ho := strip_cover E Y hc q (halo d q S) hv (by rw [halo_union];exact hsub)
    apply (Finset.card_le_card ho).trans
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun z _ => cube_outer_layer (d := d) hp hr hrq h4 z)).trans
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (halo_card hp hL hS)
  · apply (Finset.card_le_card hcov).trans
    apply Finset.card_biUnion_le.trans
    simpa using Finset.sum_le_sum (s := S) fun z hz => enlarged_card_le hp hL (hS hz)

end FixedU
