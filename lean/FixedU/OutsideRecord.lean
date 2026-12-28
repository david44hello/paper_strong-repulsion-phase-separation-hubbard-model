-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Register
public import WeakExchange.JointHotCutGauge
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

open WeakExchange.JointHotCut (gauge_removal phase_sq)
variable {W : Type} [Fintype W] [DecidableEq W] {I : Finset W}
    {κ : Type} [Fintype κ] {θ : W → ℝ}

def outsideRecord (I : Finset W) (A : Finset ↥Iᶜ) := Tensor.joinS (regionEquiv I) ∅ A

lemma outsideRecord_injective (I : Finset W) : Function.Injective (outsideRecord I) :=
  fun _ _ h => ((Tensor.joinS_inj (regionEquiv I)).mp h).2

lemma outsideRecord_exists {A : Finset W} (ha : A ⊆ Iᶜ) :
    A ∈ Set.range (outsideRecord I) := by
  obtain ⟨X,Y,rfl⟩ := Tensor.exists_joinS (regionEquiv I) A
  have he : X = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
    Finset.mem_compl.mp (ha ((Tensor.inl_mem_joinS (regionEquiv I)).mpr hx)) x.property
  exact ⟨Y,by rw [he]; rfl⟩

lemma outside_valid (A : Finset ↥Iᶜ) (σ : Fin 2) (x : TJConf ↥I) (z : TJConf ↥Iᶜ) :
    ValidRemoval σ (outsideRecord I A) (cfg I x z) ↔ ValidRemoval σ A z := by
  constructor
  · intro h a ha
    exact (Tensor.joinT_inr (regionEquiv I) x z a).symm.trans
      (h _ ((Tensor.inr_mem_joinS (regionEquiv I)).mpr ha))
  · intro h a ha
    obtain ⟨b,rfl⟩ := (regionEquiv I).surjective a
    rcases b with b|b
    · exact (Finset.notMem_empty b ((Tensor.inl_mem_joinS _).mp ha)).elim
    · exact (Tensor.joinT_inr _ x z b).trans (h b ((Tensor.inr_mem_joinS _).mp ha))

lemma outside_restore (A : Finset ↥Iᶜ) (x : TJConf ↥I) (z : TJConf ↥Iᶜ) :
    unfillHoles (outsideRecord I A) (cfg I x z) = cfg I x (unfillHoles A z) := by
  refine Tensor.funext_split (regionEquiv I) (fun b => ?_) (fun b => ?_) <;>
    simp only [unfillHoles,outsideRecord,cfg,Tensor.inl_mem_joinS,Tensor.inr_mem_joinS,
      Tensor.joinT_inl,Tensor.joinT_inr,Finset.notMem_empty,ite_false]

lemma outside_sign (A : Finset ↥Iᶜ) (x : TJConf ↥I) (z : TJConf ↥Iᶜ) :
    remSign (regionGlueSign I) (outsideRecord I A) (cfg I x z) =
      remSign (stdSign ↥Iᶜ) A z := by
  simp only [remSign,regionGlueSign,outsideRecord,cfg,Tensor.holes_joinT,Tensor.prod_joinS,
    Tensor.glue_rl,Tensor.glue_rr,Finset.prod_empty,one_mul,Finset.prod_const_one]

lemma outside_weight (A : Finset ↥Iᶜ) (x : TJConf ↥I) (z : TJConf ↥Iᶜ)
    (hθ : ∀ b ∈ I, θ b = 0) :
    remWeight θ (outsideRecord I A) (cfg I x z) = remWeight (fun a : ↥Iᶜ => θ a.val) A z := by
  have hh (a : ↥I) : θ (regionEquiv I (Sum.inl a)) = 0 := hθ _ a.property
  simp only [remWeight,outsideRecord,cfg,Tensor.holes_joinT,Tensor.prod_joinS,Finset.prod_empty,
    hh,Real.cos_zero,Finset.prod_const_one,one_mul]
  rfl

def piece (I : Finset W) (F : TJConf W → EuclideanSpace ℂ κ) (x : TJConf ↥I) (z : TJConf ↥Iᶜ) :=
  regionGauge I (cfg I x z) • F (cfg I x z)

lemma piece_inner (I : Finset W) (F : TJConf W → EuclideanSpace ℂ κ) (x y : TJConf ↥I) :
    complexReduced I F x y = ∑ z, ⟪piece I F x z,piece I F y z⟫_ℂ := by
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [piece,cfg,PiLp.inner_apply,PiLp.smul_apply,Complex.real_smul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply,map_mul,Complex.ofReal_mul,Complex.conj_ofReal]
  ring

lemma branch_piece (F : TJConf W → EuclideanSpace ℂ κ) (σ : Fin 2)
    (hθ : ∀ b ∈ I, θ b = 0) (A : Finset ↥Iᶜ) (x : TJConf ↥I) (z : TJConf ↥Iᶜ) :
    regionGauge I (cfg I x z) • removeHoles (stdSign W) σ θ F (cfg I x z) (outsideRecord I A) =
      JointHotCut.phase (stdSign W) (regionGlueSign I) (outsideRecord I A) •
        removeHoles (stdSign ↥Iᶜ) σ (fun b : ↥Iᶜ => θ b.val) (piece I F x) z A := by
  by_cases hv : ValidRemoval σ A z
  · have he := (outside_valid A σ x z).mpr hv
    have hg := gauge_removal (stdSign W) (regionGlueSign I) he
    rw [outside_sign,outside_restore] at hg
    change regionGauge I (cfg I x z) * _ = _ * regionGauge I (cfg I x (unfillHoles A z)) at hg
    simp only [removeHoles,WithLp.ofLp_toLp,he,hv,ite_true,outside_restore,outside_weight A x z hθ,
      piece,smul_smul]
    rw [← mul_assoc,hg]
    congr 1
    ring
  simp only [removeHoles,WithLp.ofLp_toLp,outside_valid,hv,ite_false,smul_zero]

end Marginal

end FixedU
