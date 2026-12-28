-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Register
public import FixedU.ActiveHoles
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

lemma mag_eq (hg : ∀ η, g η * g η = 1) (f : Vec d L) (I : Region d L) :
    occupation d I (magnitudes f) = occupation d I (LocalGauge.gauged g f) := by
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [LocalGauge.gauged,magnitudes,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,pow_two (g η),hg,one_mul]

lemma record_vacancy (hg : ∀ η, g η * g η = 1)
    (F : TJConf (V d L) → EuclideanSpace ℂ κ) (hF : nsq F = 1) (A : Region d L) :
    vacancyTotal A (recordWave hg F hF) = occupation d A F := by
  unfold vacancyTotal
  have he (i : Fin (Fintype.card κ)) :=
    mag_occupation ((recordWave hg F hF).projected i) A
  simp_rw [he,mag_eq hg]
  simp only [recordWave,amplitudes_back hg]
  rw [← occupation_register A F]
  exact Equiv.sum_comp (Fintype.equivFin κ).symm
    (fun i => occupation d A (fun η => F η i))

/-- Apply the finite-volume minimum to any normalized output of the
unperturbed joining construction. The layer term uses its actual density. -/
theorem compare_trial (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hmin : MinimumAt Z aZ (polaronR d (4/J)) m p g)
    (hs : Gap (d := d) Z.range I B) (Ξ : TJConf (V d L) → EuclideanSpace ℂ κ) (hΞ : nsq Ξ = 1)
    (ψ : Recorded d L k) (φ : Recorded d L j)
    (hi : complexReduced I Ξ = complexReduced I (amplitudes g ψ.ψ))
    (hb : complexReduced B Ξ = complexReduced B (amplitudes g φ.ψ)) (E : ℝ) :
    let R := polaronR d (4/J)
    surfaceEnergy d R (R^2*m) Finset.univ Ξ ≤
      surfaceEnergy d R (R^2*m) I (amplitudes g ψ.ψ) +
      surfaceEnergy d R (R^2*m) B (amplitudes g φ.ψ) + E →
    -p * vol d R (Finset.univ : Region d L) ≤
      surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ + E +
        (shortFactor d C₀ / R^d.toNat * occupation d (expandTwo (d := d) (layer I B)) Ξ +
          2*ε * vol d R (layer I B)) := by
  intro R h
  let X := recordWave hg.sq_one Ξ hΞ
  have he : oldSurface R m Finset.univ g X ≤ oldSurface R m I g ψ + oldSurface R m B g φ + E := by
    rw [record_old hg.sq_one Ξ hΞ,recorded_old,recorded_old]
    exact h
  have h₁ := trial_cost hA hL ht hj hc hg ha hs X ψ φ
    ((record_gram hg.sq_one Ξ hΞ I).trans hi) ((record_gram hg.sq_one Ξ hΞ B).trans hb) E he
  rw [layerCharge,record_vacancy hg.sq_one Ξ hΞ] at h₁
  exact (recorded_minimum_at ht hj hg hmin X).trans h₁

/-- Eliminate the translated reference costs. This form leaves only
the cost of the trial construction, the layer and the reference strip. -/
theorem average_outside (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (hs : Gap (d := d) Z.range I B) (ψ : Recorded d L k) (φ : Recorded d L j)
    (E : V d L → ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    let R := polaronR d (4/J)
    let Λ := (Finset.univ : Region d L)
    surfaceRecorded Z aZ R m Λ g φ ≤ (-p+δ) * vol d R Λ →
    (∀ t, -p * vol d R Λ ≤ surfaceRecorded Z aZ R m I g ψ +
      surfaceRecorded Z aZ R m B g (φ.shift hu t) + E t) →
    -p * vol d R I - δ * vol d R Λ ≤ surfaceRecorded Z aZ R m I g ψ +
      (Outside.unifSiteLaw d L).mean E + p * vol d R (layer I B) +
      Spin.stripCharge d C₀ ε * vol d R (Spin.exposed d B) := by
  intro R Λ hφ hh
  have hR : 0 < R := polaronR_pos _ (by positivity)
  have hb : vol d R B ≤ vol d R Λ := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))) (by positivity)
  have he := near_minimum_average hA hL ht hj hc hg hu B φ hφ
  have h := (Outside.unifSiteLaw d L).mean_le fun t _ => hh t
  rw [Law.mean_const,Law.mean_add,Law.mean_add,Law.mean_const] at h
  have hp := congrArg (fun v : ℝ => p * v) (layer_volume hs R)
  have hd' := mul_le_mul_of_nonneg_left hb hd
  unfold Λ R at *
  linarith only [he,h,hp,hd']

end Marginal

end FixedU
