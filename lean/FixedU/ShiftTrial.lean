-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Fringe
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal
variable {d : Dim} {L k j : ℕ} [NeZero L] {κ : Type} [Fintype κ]
    {J C₀ ε m aZ p : ℝ} {Z : Perturbation d} {g : TJConf (V d L) → ℝ} {I B : Region d L}


lemma real_marginal {κ' : Type} [Fintype κ']
    {F : TJConf (V d L) → EuclideanSpace ℂ κ} {F' : TJConf (V d L) → EuclideanSpace ℂ κ'}
    (h : complexReduced I F = complexReduced I F') : SameReducedState I F F' := by
  funext x y
  have he := congrArg Complex.re (congrFun (congrFun h x) y)
  simpa only [reducedDensity,complexReduced,Complex.re_sum,Complex.re_ofReal_mul,
    euclid_inner_real_eq_re] using he

def shifted (d : Dim) (R m C₀ : ℝ) := R^2*m - shortFactor d C₀ / R^d.toNat

def fringeCost (d : Dim) (R C₀ : ℝ) (I B : Region d L) :=
  shortFactor d C₀ / R^d.toNat * ((2*d.toNat+1:ℕ):ℝ) *
    ((boundary d L I).card + ((boundary d L B).card:ℝ))

lemma shift_surface (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ)
    (R m C₀ : ℝ) :
    surfaceEnergy d R (R^2*m) I F = surfaceEnergy d R (shifted d R m C₀) I F -
      shortFactor d C₀ / R^d.toNat * occupation d I F := by
  unfold surfaceEnergy shifted
  ring

/-- The local vacancy error can be absorbed at the trial state's chemical
potential. Only a two-step fringe of a fixed number of sites per boundary
bond remains. This avoids any extra density estimate inside the layer. -/
theorem shifted_trial (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hmin : MinimumAt Z aZ (polaronR d (4/J)) m p g)
    (hs : Gap (d := d) Z.range I B) (Ξ : TJConf (V d L) → EuclideanSpace ℂ κ) (hΞ : nsq Ξ = 1)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (hi : complexReduced I Ξ = complexReduced I (amplitudes g ψ.ψ))
    (hb : complexReduced B Ξ = complexReduced B (amplitudes g φ.ψ)) (E : ℝ) :
    let R := polaronR d (4/J)
    let μ := shifted d R m C₀
    surfaceEnergy d R μ Finset.univ Ξ ≤
      surfaceEnergy d R μ I (amplitudes g ψ.ψ) +
      surfaceEnergy d R μ B (amplitudes g φ.ψ) + E →
    -p * vol d R (Finset.univ : Region d L) ≤
      surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ + E +
        (fringeCost d R C₀ I B + 2*ε * vol d R (layer I B)) := by
  intro R μ he
  have hR : 0 < R := polaronR_pos _ (by positivity)
  let a := shortFactor d C₀ / R^d.toNat
  have hα : 0 ≤ a := by unfold a shortFactor; positivity
  have hsum := occupation_univ_eq_add_layer (gap_disjoint hs) Ξ
  rw [(real_marginal hi).occupation_eq (Finset.Subset.refl I),
    (real_marginal hb).occupation_eq (Finset.Subset.refl B)] at hsum
  have hE : surfaceEnergy d R (R^2*m) Finset.univ Ξ ≤
      surfaceEnergy d R (R^2*m) I (amplitudes g ψ.ψ) +
      surfaceEnergy d R (R^2*m) B (amplitudes g φ.ψ) +
      (E - a * occupation d (layer I B) Ξ) := by
    rw [shift_surface _ _ R m C₀,shift_surface I _ R m C₀,shift_surface B _ R m C₀,hsum]
    unfold μ at he
    unfold a
    linarith only [he]
  have ht' := compare_trial hA hL ht hj hc hg ha hmin hs Ξ hΞ ψ φ hi hb _ hE
  have hn := mul_le_mul_of_nonneg_left (layer_holes Ξ hΞ I B) hα
  unfold fringeCost
  unfold a R at *
  linarith only [ht',hn]

end Marginal

end FixedU
