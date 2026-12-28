-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HotDraw
public import WeakExchange.JointHotCutSurface
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open HubbardTexture (sq2)
open WeakExchange.Geometry

variable {d : Dim} {L k j l : ℕ} [NeZero L] {J C₀ ε p aZ m : ℝ}
  {Z : Perturbation d} {g : TJConf (V d L) → ℝ}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B W : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ]



/-- Perturbation price when joining changes the interior by the prescribed
vacancy filling. This uses only the two reduced states and the bare energy. -/
theorem modified_bound (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hR : R = polaronR d (4/J)) (hmin : MinimumAt Z aZ R m p g)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (hr1 : 1 ≤ R) (hw : 0 ≤ w) (sep : Separated R w I B)
    (q : ℕ) (hq : 1 ≤ q) (h2q : 2*q < L) (h14 : 14*R ≤ q)
    (hpl : ∀ z : Sites d L, ∀ i, ((planes d I (cube q z) i).card:ℝ) ≤ 4*(d.toNat:ℝ))
    (H : Region d L) (σ : Fin 2) (D : ℝ) (new : JointHotCut.Output d L)
    (hn : nsq new = 1) :
    let μ := shifted d R m C₀
    let S := hotBoundary d R q I H
    complexReduced I new = complexReduced I
      (removeHolesEuclidean (stdSign _) σ (thetaS d R S I) (amplitudes g ψ.ψ)) →
    complexReduced B new = complexReduced B (amplitudes g φ.ψ) →
    surfaceEnergy d R μ Finset.univ new ≤
      surfaceEnergy d R μ I (amplitudes g ψ.ψ) +
      surfaceEnergy d R μ B (amplitudes g φ.ψ) + D + JointHotCut.wallCost R I B →
    (-p) * vol d R (Finset.univ : Region d L) ≤
      surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ +
      (D + hotArea d C₀ ε * ((q:ℝ)/R)^(d.toNat-1) * H.card +
        areaPrice d R C₀ I B + 2*ε * vol d R (layer I B)) := by
  intro μ S h₁ h₃ hE
  let U := lostSites d R S I
  let E := D + JointHotCut.wallCost R I B
  have hr : 0 < R := zero_lt_one.trans_le hr1
  have hr' : (Z.range:ℝ) ≤ R := by
    rw [hR]
    exact hA.1.trans (Real.sqrt_le_iff.mpr ⟨hR ▸ hr.le,by rw [← hR]; nlinarith [hr1]⟩)
  have hs := gap_of_separated hr' hr hw (by omega : 1 < L) sep
  have hθ : ∀ x ∉ U, thetaS d R S I x = 0 := fun _ => thetaS_eq_zero_of_notMem_lostSites d R S I
  have hlost : vol d R U ≤ hotSlabVolConst d * (4*d.toNat) * ((q:ℝ)/R)^(d.toNat-1) * H.card :=
    lostSites_hotBoundary_vol_le hq (by omega) h2q hr1 h14 hpl H
  have h₄ := mul_le_mul_of_nonneg_left hlost
    (show 0 ≤ removedCost d C₀ ε by unfold removedCost shortFactor; positivity)
  have hprice := modified_trial hA hL ht hj hc hg ha (hR ▸ hmin) hs new hn ψ φ σ hθ h₁ h₃ E
  rw [← hR] at hprice
  rw [add_assoc _ D] at hE
  have h₅ := hprice hE
  unfold E JointHotCut.wallCost areaPrice fringeCost hotArea at *
  simp only [div_eq_mul_inv] at h₅ h₄ ⊢
  linarith only [h₄,h₅]

end Marginal

end FixedU
