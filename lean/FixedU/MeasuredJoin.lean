-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ShiftTrial
public import WeakExchange.JointMarginalCost
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

open MeasureTheory Whitney
open HubbardTexture (sq2)

variable {d : Dim} {L k j l : ℕ} [NeZero L] {J C₀ ε p aZ m : ℝ}
  {Z : Perturbation d} {g : TJConf (V d L) → ℝ}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B W : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ]

def sideMean (s : Side W τ P ι κ) (I B : Region d L) (K : Cells d L R w)
    (u : Spinor) (ς η μ : ℝ) (kc l : ℕ) :=
  ∫ ω, s.cost I B R w ς μ (freeRate d l) kc u (s.nonfull K η) (s.mNonfull K η) ω
    ∂readMeasure W τ P ι

def areaPrice (d : Dim) (R C₀ : ℝ) (I B : Region d L) :=
  (exchangeDensity d.toNat / (2*d.toReal) + shortFactor d C₀ * ((2*d.toNat+1:ℕ):ℝ)) *
    ((boundary d L I).card + ((boundary d L B).card:ℝ)) / R^d.toNat

set_option maxHeartbeats 1600000 in
/-- Two measured collars on a fixed draw. The original one-sided prices
are evaluated with the same slightly lowered chemical potential on both
sides. No assumption about the density of the joined wave is needed. -/
theorem measured_join (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hR : R = polaronR d (4/J)) (hmin : MinimumAt Z aZ R m p g)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (H : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (s : Side I τ P ι (Fin k)) (r : Side B τ P' ι' (Fin j))
    (hf : s.wave = amplitudes g ψ.ψ) (hf' : r.wave = amplitudes g φ.ψ)
    {u : Spinor} (hu : sq2 u = 1)
    (hl : 1 ≤ l) (hsize : 2*l+2 ≤ L) (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    (hμ : 0 ≤ shifted d R m C₀) (hRL : R ≤ L) (hwR : 64 ≤ w*R)
    (hwL : w*R ≤ 32*L) (sep : Separated R w I B) :
    let μ := shifted d R m C₀
    (-p) * vol d R (Finset.univ : Region d L) ≤
      surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ +
      (sideMean s I B K u ς η μ kc l + sideMean r I B K' u ς η μ kc l +
      bulkError R μ I B + areaPrice d R C₀ I B + 2*ε * vol d R (layer I B)) := by
  subst R
  intro μ
  let R := polaronR d (4/J)
  obtain ⟨_,_,Ξ,_,hn,_,hi,hb',he⟩ :=
    H.marginal_comparison K K' s r hu hl hsize hb hb' hτ h₁ h₂ hμ hRL hwR hwL sep
  have hr : 0 < R := zero_lt_one.trans_le H.hR
  have hz : (Z.range:ℝ) ≤ R := hA.1.trans
    (Real.sqrt_le_iff.mpr ⟨hr.le,by nlinarith [show 1 ≤ R from H.hR]⟩)
  have hs := gap_of_separated hz hr (by linarith [H.hw] : 0 ≤ w) (by omega : 1 < L) sep
  let A := (exchangeDensity d.toNat / (2*d.toReal) *
          ((boundary d L I).card + ((boundary d L B).card:ℝ))) / R^d.toNat
  let E := sideMean s I B K u ς η μ kc l + sideMean r I B K' u ς η μ kc l +
    bulkError R μ I B + A
  have hE : surfaceEnergy d R μ Finset.univ Ξ ≤
      surfaceEnergy d R μ I (amplitudes g ψ.ψ) + surfaceEnergy d R μ B (amplitudes g φ.ψ) + E := by
    rw [← hf,← hf']
    unfold E
    rw [← add_assoc,← add_assoc,← add_assoc]
    exact he
  rw [hf] at hi
  rw [hf'] at hb'
  have h := shifted_trial hA hL ht hj hc hg ha hmin hs Ξ hn ψ φ hi hb' E hE
  refine h.trans_eq ?_
  unfold E A areaPrice fringeCost R
  ring

end Marginal

end FixedU
