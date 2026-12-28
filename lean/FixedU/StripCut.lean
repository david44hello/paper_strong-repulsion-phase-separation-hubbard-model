-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ExteriorSplit
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L r : ℕ} [NeZero L] {J C₀ ε : ℝ} {Z : Perturbation d}

lemma boundary_strip (hr : 1 ≤ r) (F : Region d L) :
    ((boundary d L F).card : ℝ) ≤
      (2*d.toNat : ℕ) * ((Spin.edgeStrip (d := d) r F).card : ℝ) := by
  let B := Spin.edgeStrip (d := d) r F
  have h : boundary d L F ⊆
      (B ×ˢ Finset.univ).filter (fun e => (torusGraph d.toNat L).Adj e.1 e.2) := by
    intro e he
    obtain ⟨hxy,ha⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨hx,e.2,Finset.mem_compl.mp hy,by rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha]; exact hr⟩,
      Finset.mem_univ _⟩,ha⟩
  apply (Nat.cast_le.mpr (Finset.card_le_card h)).trans
  have hb := Finset.sum_le_sum (s := B) fun x _ => Spin.adj_sum (d := d) x zero_le_one
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,mul_comm] at hb
  rw [← Finset.sum_product',← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hb
  exact hb

lemma singlet_local_cut (E Y : Region d L) (f : TJConf (V d L) → ℂ) :
    singlets d E f ≤ singlets d (E \ Y) f + singlets d (E ∩ Y) f +
      (boundary d L (E \ Y)).card * nsq f := by
  let F := E \ Y
  let W := fun e : V d L × V d L => if e.1 ∈ E ∧ e.2 ∈ E then qf (singletMat e.1 e.2) f else 0
  have hW (I : Region d L) :
      ∑ e ∈ bonds d L I, W e = 2 * singlets d (I ∩ E) f := by
    unfold W singlets
    rw [← Finset.sum_filter,show (bonds d L I).filter (fun e => e.1 ∈ E ∧ e.2 ∈ E) =
      bonds d L (I ∩ E) by ext; simp [bonds]; tauto]
    ring
  have hh (I : Region d L) :
      ∑ e ∈ boundary d L I, W e ≤ (boundary d L I).card * nsq f := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ => ?_
    unfold W
    split
    · exact CubeTrial.qf_singletMat_le _ _ f
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := hh Fᶜ
  rw [boundary_compl] at h1
  have h := partition_bonds d F W
  rw [hW,hW,hW,Finset.univ_inter,show F ∩ E = F by ext; simp [F]; tauto,
    show Fᶜ ∩ E = E ∩ Y by ext; simp [F]; tauto] at h
  change singlets d E f ≤ singlets d F f + singlets d (E ∩ Y) f +
    (boundary d L F).card * nsq f
  linarith only [hh F,h1,h]

/-- The outer error is confined to the outer layers of the active cubes,
even when the exterior itself has an irregular boundary. -/
lemma strip_cover (E Y : Region d L) (hc : Spin.edgeStrip (d := d) r E ⊆ Y)
    (q : ℕ) (S : Region d L) (hcov : E ∩ Y ⊆ S.biUnion (cube q))
    (hsub : S.biUnion (cube q) ⊆ Y) :
    Spin.edgeStrip (d := d) r (E \ Y) ⊆
      S.biUnion (fun z => Spin.edgeStrip (d := d) r (cube q z)ᶜ) := by
  intro x hx
  obtain ⟨hF,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨he,hny⟩ := Finset.mem_sdiff.mp hF
  have hye : y ∈ E := by
    by_contra hn
    exact hny (hc (Finset.mem_filter.mpr ⟨he,y,hn,hxy⟩))
  have hyy : y ∈ Y := by
    by_contra hn
    exact hy (Finset.mem_sdiff.mpr ⟨hye,hn⟩)
  obtain ⟨z,hz,hz'⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_inter.mpr ⟨hye,hyy⟩))
  exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr
    ⟨Finset.mem_compl.mpr (fun h => hny (hsub (Finset.mem_biUnion.mpr ⟨z,hz,h⟩))),
      y,fun h => Finset.mem_compl.mp h hz',hxy⟩⟩

/-- Increasing the declared range to one allows the exchange cut even
for the zero potential. The local operators do not change. -/
lemma widen_range (hA : Z.Admissible J C₀ ε) (hR : 1 ≤ polaronR d (4/J)) :
    ({Z with range := max 1 Z.range} : Perturbation d).Admissible J C₀ ε := by
  have hw : Z.range ≤ max 1 Z.range := le_max_right _ _
  refine ⟨?_,?_,?_⟩
  · change ((max 1 Z.range : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (Real.one_le_sqrt.mpr hR) hA.1
  · intro sh hsh
    obtain ⟨hc,hd⟩ := hA.2.1 sh hsh
    exact ⟨hc.trans hw,fun a ha b hb j => (hd a ha b hb j).trans (Int.ofNat_le.mpr hw)⟩
  · intro L inst hl ht
    obtain ⟨h,hn⟩ := hA.2.2 L (lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) hl) ht
    refine ⟨fun S => ?_,hn⟩
    obtain ⟨hf,hr,hs,hs',hN,hv⟩ := h S
    exact ⟨hf,hr,fun h => ⟨(hs h).1.trans (min_le_min le_rfl hw),(hs h).2⟩,
      fun h => ⟨(hs' h).1.trans hw,(hs' h).2⟩,hN,hv⟩

end FixedU
