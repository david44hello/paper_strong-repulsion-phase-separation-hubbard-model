-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.OutsideRecord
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

abbrev WaveSpace (W κ : Type) [Fintype W] [Fintype κ] :=
  PiLp 2 (fun _ : TJConf W => EuclideanSpace ℂ κ)

def removeIso (s : SignRule W) (σ : Fin 2) (θ : W → ℝ) :
    WaveSpace W κ →ₗᵢ[ℂ] WaveSpace W (Finset W × κ) where
  toFun f := WithLp.toLp 2 (removeHolesEuclidean s σ θ f)
  map_add' f g := by
    ext η ⟨A,i⟩
    change removeHoles s σ θ (f+g : WaveSpace W κ) η A i =
      removeHoles s σ θ f η A i + removeHoles s σ θ g η A i
    by_cases h : ValidRemoval σ A η <;> simp [removeHoles,h,smul_add]
  map_smul' c f := by
    ext η ⟨A,i⟩
    change removeHoles s σ θ (c • f : WaveSpace W κ) η A i = c * removeHoles s σ θ f η A i
    by_cases h : ValidRemoval σ A η <;> simp [removeHoles,h,Complex.real_smul,mul_left_comm]
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    change (∑ η, ‖flattenRemovedEuclidean W κ (removeHoles s σ θ f η)‖^2) = nsq f
    simp_rw [LinearIsometry.norm_map]
    exact nsq_removeHoles s σ θ f

lemma remove_inner (s : SignRule W) (σ : Fin 2) (θ : W → ℝ)
    (f g : TJConf W → EuclideanSpace ℂ κ) :
    (∑ η, ⟪removeHolesEuclidean s σ θ f η,removeHolesEuclidean s σ θ g η⟫_ℂ) =
      ∑ η, ⟪f η,g η⟫_ℂ := by
  have h := (removeIso (κ := κ) s σ θ).inner_map_map (WithLp.toLp 2 f) (WithLp.toLp 2 g)
  rw [PiLp.inner_apply,PiLp.inner_apply] at h
  exact h

lemma flat_inner (s : SignRule W) (σ : Fin 2) (θ : W → ℝ)
    (f g : TJConf W → EuclideanSpace ℂ κ) (η : TJConf W) :
    ⟪removeHolesEuclidean s σ θ f η,removeHolesEuclidean s σ θ g η⟫_ℂ =
      ∑ A, ⟪removeHoles s σ θ f η A,removeHoles s σ θ g η A⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [PiLp.inner_apply]
  rfl

lemma sign_inner {a : ℝ} (ha : a*a = 1) (f g : EuclideanSpace ℂ κ) :
    ⟪a • f,a • g⟫_ℂ = ⟪f,g⟫_ℂ := by
  have hh : (a:ℂ) * a = 1 := by exact_mod_cast ha
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.smul_apply,Complex.real_smul,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  linear_combination g i * conj (f i) * hh

lemma piece_remove_inner (F : TJConf W → EuclideanSpace ℂ κ) (σ : Fin 2)
    (hθ : ∀ b ∈ I, θ b = 0) (x y : TJConf ↥I) (z : TJConf ↥Iᶜ) :
    let G := removeHolesEuclidean (stdSign W) σ θ F
    let H := fun a => removeHolesEuclidean (stdSign ↥Iᶜ) σ
      (fun b : ↥Iᶜ => θ b.val) (piece I F a) z
    ⟪piece I G x z,piece I G y z⟫_ℂ = ⟪H x,H y⟫_ℂ := by
  intro G H
  have he : ⟪piece I G x z,piece I G y z⟫_ℂ =
      ∑ A : Finset W, ⟪regionGauge I (cfg I x z) • removeHoles (stdSign W) σ θ F (cfg I x z) A,
          regionGauge I (cfg I y z) • removeHoles (stdSign W) σ θ F (cfg I y z) A⟫_ℂ := by
    rw [PiLp.inner_apply,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [PiLp.inner_apply]
    rfl
  rw [he]
  unfold H
  rw [flat_inner]
  symm
  refine Fintype.sum_of_injective (outsideRecord I) (outsideRecord_injective I) _ _
    (fun A hA => ?_) fun A => ?_
  · have hn : ¬A ⊆ Iᶜ := fun h => hA (outsideRecord_exists h)
    have hs (a : W) (ha : a ∉ Iᶜ) : Real.sin (θ a) = 0 := by
      rw [hθ a (by simpa using ha),Real.sin_zero]
    rw [removeHoles_apply_eq_zero_of_not_subset hs F _ hn,smul_zero,inner_zero_left]
  · rw [branch_piece F σ hθ,branch_piece F σ hθ,sign_inner (phase_sq _ _ _)]

/-- Tracing over all removal records preserves the entire complex reduced
state on the region where the angles vanish, including its off-diagonal entries. -/
theorem removal_marginal (F : TJConf W → EuclideanSpace ℂ κ) (σ : Fin 2)
    (hθ : ∀ b ∈ I, θ b = 0) :
    complexReduced I (removeHolesEuclidean (stdSign W) σ θ F) = complexReduced I F := by
  funext x y
  rw [piece_inner,piece_inner]
  exact (Finset.sum_congr rfl (fun z _ => piece_remove_inner F σ hθ x y z)).trans
    (remove_inner _ _ _ (piece I F x) (piece I F y))

end Marginal

end FixedU
