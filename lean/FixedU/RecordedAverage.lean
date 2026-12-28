-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SurfaceAverage
public import FixedU.LevelMinimum
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L n : ℕ} [NeZero L] {J C₀ ε aZ m p δ : ℝ} {Z : Perturbation d}
  {g : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}

def Recorded.shift (φ : Recorded d L n) (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (t : V d L) :
    Recorded d L n where
  ψ i := Spin.pull (Spin.shiftO (d := d) t) (u t) (φ.ψ i)
  projected i := Spin.projected_pull _ _ (φ.projected i)
  unit := by simp only [Spin.pull_norm (hu t),φ.unit]

/-- The translation mean for a finite history. The error depends only on the strip
of the reference region, even for superpositions of different particle numbers. -/
theorem recorded_average (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (A : Region d L) (φ : Recorded d L n) (aZ m : ℝ) :
    let R := polaronR d (4/J)
    (Outside.unifSiteLaw d L).mean (fun t => surfaceRecorded Z aZ R m A g (φ.shift hu t)) ≤
      A.card / (torusSites d L:ℝ) * surfaceRecorded Z aZ R m Finset.univ g φ +
      Spin.stripCharge d C₀ ε * vol d R (Spin.exposed d A) := by
  intro R
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Spin.mean_surface hA hL ht hj hc hg hu (φ.projected i) A aZ m
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,φ.unit,mul_one] at h
  unfold surfaceRecorded
  rw [Law.mean_sum]
  exact h

theorem near_minimum_average (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (A : Region d L) (φ : Recorded d L n)
    (hφ : surfaceRecorded Z aZ (polaronR d (4/J)) m Finset.univ g φ ≤
      (-p+δ) * vol d (polaronR d (4/J)) (Finset.univ : Region d L)) :
    let R := polaronR d (4/J)
    (Outside.unifSiteLaw d L).mean (fun t => surfaceRecorded Z aZ R m A g (φ.shift hu t)) ≤
      (-p+δ) * vol d R A +
      Spin.stripCharge d C₀ ε * vol d R (Spin.exposed d A) := by
  intro R
  refine (recorded_average hA hL ht hj hc hg hu A φ aZ m).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left hφ (by positivity : 0 ≤ A.card / (torusSites d L:ℝ))).trans_eq ?_
  rw [mul_left_comm,Spin.fraction_vol]

/-- A prescribed minimum, including the normalization of Proposition 4.1,
controls all recorded states even if they are not in any single sector. -/
theorem recorded_minimum_at (ht : IsEvenTorusSize L) (hj : 0 < J)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hmin : MinimumAt Z aZ (polaronR d (4/J)) m p g) (φ : Recorded d L n) :
    let R := polaronR d (4/J)
    (-p) * vol d R (Finset.univ : Region d L) ≤ surfaceRecorded Z aZ R m Finset.univ g φ := by
  intro R
  obtain ⟨k,hk⟩ := minimizing_level Z J m L
  have he := hmin.2 (minimum_at_level hj ht hg aZ hk).1
  rw [neg_neg] at he
  exact he.trans (minimum_recorded hj ht hg aZ hk φ)

end FixedU
