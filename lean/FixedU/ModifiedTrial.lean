-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.MeasuredJoin
public import FixedU.RemovalBound
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

variable {d : Dim} {L n k j : ℕ} [NeZero L] {κ : Type} [Fintype κ]
    {J C₀ ε m aZ p : ℝ} {Z : Perturbation d} {g : TJConf (V d L) → ℝ} {I B U : Region d L}
    {θ : V d L → ℝ}

lemma count_change (I : Region d L) (hθ : ∀ x ∉ U, θ x = 0) (σ : Fin 2)
    (F : TJConf (V d L) → EuclideanSpace ℂ κ) (hf : nsq F = 1) :
    occupation d I F - occupation d I (removeHolesEuclidean (stdSign _) σ θ F) ≤ U.card := by
  rw [(removeHolesEuclidean_observables_eq d 0 0 I σ θ F).2.1,occupation_sub_removeHoles]
  have he : (U.card:ℝ) = ∑ x ∈ U, (1:ℝ) := by simp
  rw [he]
  let f := fun x => Real.sin (θ x) ^2 * Exclusion.siteWt F x
  have hs : ∑ x ∈ I ∩ U, f x = ∑ x ∈ I, f x := by
    refine Finset.sum_subset Finset.inter_subset_left fun x hx hu => ?_
    have hn : x ∉ U := fun h => hu (Finset.mem_inter.mpr ⟨hx,h⟩)
    simp [f,hθ x hn]
  change (∑ x ∈ I, f x) ≤ _
  rw [← hs]
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun x _ _ => mul_nonneg (sq_nonneg _) (siteWt_nonneg F x))).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  exact (mul_le_of_le_one_left (siteWt_nonneg F x)
    (show Real.sin (θ x)^2 ≤ 1 by nlinarith [Real.sin_sq_add_cos_sq (θ x)])).trans
    ((siteWt_le_nsq F x).trans_eq hf)

def removedCost (d : Dim) (C₀ ε : ℝ) := 3 * shortFactor d C₀ + 2 * ε

/-- The comparison at the shifted potential allows a change to the first
input by hole removal. Only the volume of the sites touched is charged. -/
theorem changed_input (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (ψ : Recorded d L k) (σ : Fin 2) (hθ : ∀ x ∉ U, θ x = 0) (I : Region d L)
    (aZ m : ℝ) :
    let R := polaronR d (4/J)
    let μ := shifted d R m C₀
    let X := afterRemoval hg.sq_one ψ σ θ
    surfaceRecorded Z aZ R m I g X -
        surfaceEnergy d R μ I (amplitudes g X.ψ) ≤
      surfaceRecorded Z aZ R m I g ψ -
        surfaceEnergy d R μ I (amplitudes g ψ.ψ) + removedCost d C₀ ε * vol d R U := by
  intro R μ X
  let F := amplitudes g ψ.ψ
  let G := removeHolesEuclidean (stdSign _) σ θ F
  have he : complexReduced I (amplitudes g X.ψ) = complexReduced I G :=
    record_gram hg.sq_one G (removed_unit hg.sq_one ψ σ θ) I
  have h₁ := count_change I hθ σ F (amplitudes_unit hg.sq_one ψ)
  have hR : 0 < R := polaronR_pos _ (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ shortFactor d C₀ / R^d.toNat by unfold shortFactor; positivity)
  have h₃ := (abs_le.mp (removal_correction hA hL ht hj hc hg ψ σ hθ I aZ)).2
  rw [surface_eq,surface_eq,recorded_old,recorded_old,shift_surface _ _ R m C₀,
    shift_surface _ _ R m C₀,(real_marginal he).occupation_eq (Finset.Subset.refl I)]
  unfold μ removedCost
  unfold X G F R at *
  simp only [vol,div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

theorem modified_trial (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hmin : MinimumAt Z aZ (polaronR d (4/J)) m p g)
    (hs : Gap (d := d) Z.range I B) (Ξ : TJConf (V d L) → EuclideanSpace ℂ κ) (hΞ : nsq Ξ = 1)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (σ : Fin 2) (hθ : ∀ x ∉ U, θ x = 0)
    (hi : complexReduced I Ξ = complexReduced I (removeHolesEuclidean (stdSign _) σ θ
      (amplitudes g ψ.ψ)))
    (hb : complexReduced B Ξ = complexReduced B (amplitudes g φ.ψ)) (E : ℝ) :
    let R := polaronR d (4/J)
    let μ := shifted d R m C₀
    surfaceEnergy d R μ Finset.univ Ξ ≤
      surfaceEnergy d R μ I (amplitudes g ψ.ψ) +
      surfaceEnergy d R μ B (amplitudes g φ.ψ) + E →
    -p * vol d R (Finset.univ : Region d L) ≤
      surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ + E +
        (fringeCost d R C₀ I B + 2*ε * vol d R (layer I B) + removedCost d C₀ ε * vol d R U) := by
  intro R μ he
  let X := afterRemoval hg.sq_one ψ σ θ
  have hi' : complexReduced I Ξ = complexReduced I (amplitudes g X.ψ) :=
    hi.trans (record_gram hg.sq_one _ (removed_unit hg.sq_one ψ σ θ) I).symm
  let E' := E + surfaceEnergy d R μ I (amplitudes g ψ.ψ) - surfaceEnergy d R μ I (amplitudes g X.ψ)
  have he' : surfaceEnergy d R μ Finset.univ Ξ ≤
      surfaceEnergy d R μ I (amplitudes g X.ψ) + surfaceEnergy d R μ B (amplitudes g φ.ψ) + E' :=
    he.trans_eq (by unfold E'; ring)
  have h₁ := shifted_trial hA hL ht hj hc hg ha hmin hs Ξ hΞ X φ hi' hb E' he'
  have h₂ := changed_input hA hL ht hj hc hg ψ σ hθ I aZ m
  unfold E' μ X R at *
  linarith only [h₁,h₂]

end Marginal

end FixedU
