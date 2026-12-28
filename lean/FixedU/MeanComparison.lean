-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.MeasuredJoin
public import WeakExchange.GlueAverageArea
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

open GlueAverage CellSurface
variable {d : Dim} {L q b l k j : ℕ} [NeZero L] {J C₀ ε p aZ m R w : ℝ}
  {Z : Perturbation d} {g : TJConf (V d L) → ℝ}
  {u : V d L → Occupation d L → ℝ}

def boundaryCoeff (d : Dim) (C₀ : ℝ) :=
  exchangeDensity d.toNat / (2*d.toReal) + shortFactor d C₀ * ((2*d.toNat+1:ℕ):ℝ)

def totalBoundary (d : Dim) (C₀ ε : ℝ) :=
  (2 * boundaryCoeff d C₀ + Spin.stripCharge d C₀ ε) * bondCoeff d

def exteriorError (R : ℝ) (I B : Region d L) (C₀ ε M : ℝ) :=
  areaPrice d R C₀ I B + Spin.stripCharge d C₀ ε * vol d R (Spin.exposed d B) +
    M * vol d R (layer I B)

lemma point_error (hr : 0 < R) (hc : 0 ≤ C₀) (he : 0 ≤ ε) (I B : Region d L) (M : ℝ) :
    exteriorError R I B C₀ ε M ≤
      boundaryCoeff d C₀ * ((boundary d L I).card / R^d.toNat) +
      (boundaryCoeff d C₀ + Spin.stripCharge d C₀ ε) * ((boundary d L B).card / R^d.toNat) +
      M * vol d R (layer I B) := by
  have hs : 0 ≤ Spin.stripCharge d C₀ ε := by unfold Spin.stripCharge shortFactor; positivity
  have hb : vol d R (Spin.exposed d B) ≤ (boundary d L B).card / R^d.toNat :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (by positivity)
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hs)) le_rfl).trans_eq ?_
  unfold areaPrice boundaryCoeff
  ring

lemma mean_error (hq : 2 ≤ q) (hp : CellParams L b l) (hd : q ∣ L) (hL : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    {S : Region d L} (hS : S ⊆ corners d L q) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    {M : ℝ} (hM : 0 ≤ M) :
    let O := S.biUnion (cube q)
    let π := draws d L hq b l
    π.mean (fun a => exteriorError R (left O a) (right (gap R w) O a) C₀ ε M) ≤
      (totalBoundary d C₀ ε / R + M * shellCoeff d * w) * area q R O := by
  intro O π
  obtain ⟨h₁,h₂,h₃⟩ := mean_bounds hq hp hd hL hR hw hl hs hS
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hs' : 0 ≤ Spin.stripCharge d C₀ ε := by unfold Spin.stripCharge shortFactor; positivity
  have hc' : 0 ≤ boundaryCoeff d C₀ := by
    have := Sec1.exchangeDensity_pos d
    have := Sec1.dim_toReal_pos d
    unfold boundaryCoeff shortFactor
    positivity
  refine (π.mean_le fun a _ => point_error hr hc he (left O a) (right (gap R w) O a) M).trans ?_
  rw [Law.mean_add,Law.mean_add,Law.mean_scale,Law.mean_scale,Law.mean_scale]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ hc')
    (mul_le_mul_of_nonneg_left h₃ (add_nonneg hc' hs'))) (mul_le_mul_of_nonneg_left h₁ hM)).trans_eq ?_
  unfold O totalBoundary
  ring

/-- Average over both snapped partitions and all translations. The
reported error involves only boundary cubes, apart from the independently
chosen near-minimizer tolerance. -/
theorem mean_comparison (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (hr : R = polaronR d (4/J))
    (hq : 2 ≤ q) (hp : CellParams L b l) (hd : q ∣ L) (h2 : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    {S : Region d L} (hS : S ⊆ corners d L q)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (E : Draw d L q b l → V d L → ℝ) {M δ c : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hcap : c+p ≤ M) :
    let O := S.biUnion (cube q)
    let π := draws d L hq b l
    let Λ := (Finset.univ : Region d L)
    let ρ := Exterior.law hq b l O
    surfaceRecorded Z aZ R m Λ g φ ≤ (-p+δ) * vol d R Λ →
    (∀ a, 0 < π.weight a →
      let I := left O a
      let B := right (gap R w) O a
      Gap (d := d) Z.range I B ∧
      ∀ t, -p * vol d R Λ ≤ surfaceRecorded Z aZ R m I g ψ +
        surfaceRecorded Z aZ R m B g (φ.shift hu t) +
          (E a t + areaPrice d R C₀ I B + c * vol d R (layer I B))) →
    -p * ρ.mean (vol d R) - δ * vol d R Λ ≤
      ρ.mean (fun I => surfaceRecorded Z aZ R m I g ψ) +
      π.mean (fun a => (Outside.unifSiteLaw d L).mean (E a)) +
      (totalBoundary d C₀ ε / R + M * shellCoeff d * w) * area q R O := by
  intro O π Λ ρ hφ h
  have hR' := zero_lt_one.trans_le hR
  have hprice := mean_error hq hp hd h2 hR hw hl hs hS hc he hM
  have each (a : Draw d L q b l) (ha : 0 < π.weight a) :
      -p * vol d R (left O a) + -(δ * vol d R Λ) ≤
      surfaceRecorded Z aZ R m (left O a) g ψ + (Outside.unifSiteLaw d L).mean (E a) +
      exteriorError R (left O a) (right (gap R w) O a) C₀ ε M := by
    obtain ⟨hgap,hcst⟩ := h a ha
    let I := left O a
    let B := right (gap R w) O a
    have ha' := average_outside hA hL ht hj hc hg hu hgap ψ φ
      (fun t => E a t + areaPrice d R C₀ I B + c * vol d R (layer I B)) (p := p) (aZ := aZ) (m := m) hδ
    rw [← hr] at ha'
    have hb := ha' hφ hcst
    rw [Law.mean_add, Law.mean_add,Law.mean_const,Law.mean_const] at hb
    have hm := mul_le_mul_of_nonneg_right hcap (show 0 ≤ vol d R (layer I B) by unfold vol; positivity)
    unfold exteriorError
    unfold I B at *
    linarith only [hm,hb]
  have hm := π.mean_le each
  rw [Law.mean_add,Law.mean_scale,Law.mean_const,Law.mean_add,Law.mean_add] at hm
  unfold π at hm
  rw [mean_left hq b l O (vol d R),mean_left hq b l O (fun I => surfaceRecorded Z aZ R m I g ψ)] at hm
  rw [sub_eq_add_neg]
  exact hm.trans (add_le_add le_rfl hprice)

end Marginal

end FixedU
