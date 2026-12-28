-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ModifiedTrial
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


def hotMean (s : Side I τ P ι (Fin k)) (r : Side B τ P' ι' (Fin j))
    (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w) {u : Spinor} (hu : sq2 u = 1)
    (sep : Separated R w I B) (q l : ℕ) (H : Region d L) (μ : ℝ) :=
  let C := A.collar K K' s r hu (SpinScales.gap_of_separated s r sep)
  let D := JointHotCut.forced C K q H
  ∫ ω, JointHotCut.leftCost D (hotBoundary d R q I H) ζ μ (freeRate d l) ω ∂readMeasure I τ P ι

def hotArea (d : Dim) (C₀ ε : ℝ) :=
  removedCost d C₀ ε * hotSlabVolConst d * (4 * d.toNat)

set_option maxHeartbeats 2000000 in
/-- Comparison on a single surface draw with modified interior, in either
dimension. The first-side price and hot set are computed before removal. -/
theorem hot_draw (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hR : R = polaronR d (4/J)) (hmin : MinimumAt Z aZ R m p g)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (s : Side I τ P ι (Fin k)) (r : Side B τ P' ι' (Fin j))
    (hf : s.wave = amplitudes g ψ.ψ) (hf' : r.wave = amplitudes g φ.ψ)
    {u : Spinor} (hu : sq2 u = 1)
    (hl : 1 ≤ l) (hsize : 2*l+2 ≤ L) (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₂ : SectorMixture r.wave)
    (hμ : 0 ≤ shifted d R m C₀) (hRL : R ≤ L) (hwR : 64 ≤ w*R)
    (hwL : w*R ≤ 32*L) (sep : Separated R w I B)
    (hz : 4*ζ+1/R ≤ 1) (q : ℕ) (hq : 1 ≤ q) (h2q : 2*q < L) (h14 : 14*R ≤ q)
    (hpl : ∀ z : Sites d L, ∀ i, ((planes d I (cube q z) i).card:ℝ) ≤ 4*(d.toNat:ℝ))
    (H : Region d L) (σ : Fin 2) (D : ℝ) (old new : JointHotCut.Output d L) :
    let μ := shifted d R m C₀
    let C := A.collar K K' s r hu (SpinScales.gap_of_separated s r sep)
    JointHotCut.Modification C K q H μ σ old new →
    JointHotCut.interiorBoundary R μ ζ I new ≤ surfaceEnergy d R μ I s.wave + D →
    (-p) * vol d R (Finset.univ : Region d L) ≤
      surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ +
      (D + hotArea d C₀ ε * ((q:ℝ)/R)^(d.toNat-1) * H.card +
        hotMean s r A K K' hu sep q l H μ + sideMean r I B K' u ς η μ kc l +
        bulkError R μ I B + areaPrice d R C₀ I B + 2*ε * vol d R (layer I B)) := by
  intro μ C hm hi
  let S := hotBoundary d R q I H
  let U := lostSites d R S I
  let X := hotMean s r A K K' hu sep q l H μ
  let Y := sideMean r I B K' u ς η μ kc l
  let E := D + X + Y + bulkError R μ I B + JointHotCut.wallCost R I B
  obtain ⟨_,_,hcost⟩ := JointHotCut.marginal C K q H μ σ hl hsize hb hb' hτ h₂ hz hμ hRL hwR hwL sep
    (JointHotCut.variation K q H A K' s r hu (SpinScales.gap_of_separated s r sep) hwR) hm
  have hE : surfaceEnergy d R μ Finset.univ new ≤
      surfaceEnergy d R μ I (amplitudes g ψ.ψ) + surfaceEnergy d R μ B (amplitudes g φ.ψ) + E := by
    rw [← hf,← hf']
    change surfaceEnergy d R μ Finset.univ new ≤ JointHotCut.interiorBoundary R μ ζ I new +
      surfaceEnergy d R μ B r.wave + X + Y + bulkError R μ I B + JointHotCut.wallCost R I B at hcost
    unfold E
    linarith only [hi,hcost]
  have hr : 0 < R := zero_lt_one.trans_le A.hR
  have hr' : (Z.range:ℝ) ≤ R := by
    rw [hR]
    exact hA.1.trans (Real.sqrt_le_iff.mpr ⟨hR ▸ hr.le,by rw [← hR]; nlinarith [A.hR]⟩)
  have hs := gap_of_separated hr' hr (by linarith [A.hw] : 0 ≤ w) (by omega : 1 < L) sep
  have h₁ := hm.first
  change complexReduced I new = complexReduced I
    (removeHolesEuclidean (stdSign _) σ (thetaS d R S I) s.wave) at h₁
  rw [hf] at h₁
  have h₃ := hm.second
  rw [hf'] at h₃
  have hθ : ∀ x ∉ U, thetaS d R S I x = 0 := fun _ => thetaS_eq_zero_of_notMem_lostSites d R S I
  have hlost : vol d R U ≤ hotSlabVolConst d * (4*d.toNat) * ((q:ℝ)/R)^(d.toNat-1) * H.card :=
    lostSites_hotBoundary_vol_le hq (by omega) h2q A.hR h14 hpl H
  have h₄ := mul_le_mul_of_nonneg_left hlost
    (show 0 ≤ removedCost d C₀ ε by unfold removedCost shortFactor; positivity)
  have hprice := modified_trial hA hL ht hj hc hg ha (hR ▸ hmin) hs new hm.unit ψ φ σ hθ h₁ h₃ E
  rw [← hR] at hprice
  have h₅ := hprice hE
  change _ ≤ _ + (D + _ + X + Y + _ + _ + _)
  unfold E JointHotCut.wallCost areaPrice fringeCost hotArea at *
  simp only [div_eq_mul_inv] at h₅ h₄ ⊢
  linarith only [h₄,h₅]

end Marginal

end FixedU
