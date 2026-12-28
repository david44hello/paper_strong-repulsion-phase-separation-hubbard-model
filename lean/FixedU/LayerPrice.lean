-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LayerBound
public import FixedU.RecordedAverage
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

variable {d : Dim} {L n k j : ℕ} [NeZero L] {Z : Perturbation d} {J C₀ ε m aZ : ℝ}
  {g : TJConf (V d L) → ℝ} {I B : Region d L}

def correction (Z : Perturbation d) (R aZ : ℝ) (I : Region d L) (φ : Recorded d L n) :=
  R^2 * (∑ i, Spin.localZ Z I (φ.ψ i)) + (aZ - exchangeDensity d.toNat) * vol d R I

def oldSurface (R m : ℝ) (I : Region d L) (g : TJConf (V d L) → ℝ) (φ : Recorded d L n) :=
  ∑ i, surfaceEnergy d R (R^2*m) I (φ.waves g i)

lemma surface_eq (Z : Perturbation d) (R m aZ : ℝ) (I : Region d L)
    (g : TJConf (V d L) → ℝ) (φ : Recorded d L n) :
    surfaceRecorded Z aZ R m I g φ = oldSurface R m I g φ + correction Z R aZ I φ := by
  simp only [surfaceRecorded,surfaceZ,oldSurface,Recorded.waves,correction,Finset.sum_add_distrib,
    ← Finset.mul_sum,φ.unit,mul_one,add_assoc]

def layerCharge (R C₀ ε : ℝ) (I B : Region d L) (Ξ : Recorded d L n) :=
  shortFactor d C₀ / R^d.toNat * vacancyTotal (expandTwo (d := d) (layer I B)) Ξ +
  2*ε * vol d R (layer I B)

/-- The correction in the trial-state upper bound of Section 4, step 1.
Neither the energy nor the hole count incurs a volume error on the retained regions. -/
theorem layer_price (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hs : Gap (d := d) Z.range I B) (Ξ : Recorded d L n)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (hi : complexReduced I (amplitudes g Ξ.ψ) = complexReduced I (amplitudes g ψ.ψ))
    (hb : complexReduced B (amplitudes g Ξ.ψ) = complexReduced B (amplitudes g φ.ψ)) :
    let R := polaronR d (4/J)
    correction Z R aZ Finset.univ Ξ ≤ correction Z R aZ I ψ + correction Z R aZ B φ +
      layerCharge R C₀ ε I B Ξ := by
  intro R
  have hR : 0 < R := polaronR_pos _ (by positivity)
  have hvol : 0 ≤ vol d R (layer I B) := by unfold vol; positivity
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hvol
  have h₂ := recorded_charge hA hL ht hj hc Ξ (layer I B)
  unfold correction layerCharge
  simp_rw [separate_terms hA hL ht hs,Finset.sum_add_distrib]
  rw [preserve_local ht hg Ξ ψ hi,preserve_local ht hg Ξ φ hb,layer_volume hs]
  unfold R at *
  linarith only [h₁,h₂]

theorem trial_cost (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hs : Gap (d := d) Z.range I B) (Ξ : Recorded d L n)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (hi : complexReduced I (amplitudes g Ξ.ψ) = complexReduced I (amplitudes g ψ.ψ))
    (hb : complexReduced B (amplitudes g Ξ.ψ) = complexReduced B (amplitudes g φ.ψ))
    (E : ℝ) :
    let R := polaronR d (4/J)
    oldSurface R m Finset.univ g Ξ ≤ oldSurface R m I g ψ + oldSurface R m B g φ + E →
    surfaceRecorded Z aZ R m Finset.univ g Ξ ≤
      surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ + E + layerCharge R C₀ ε I B Ξ := by
  intro R he
  have h := layer_price hA hL ht hj hc hg ha hs Ξ ψ φ hi hb
  simp only [surface_eq]
  unfold R at *
  linarith only [he,h]

end Marginal

end FixedU
