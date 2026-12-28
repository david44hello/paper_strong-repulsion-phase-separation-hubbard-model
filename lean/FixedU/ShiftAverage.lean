-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ShiftBound
public import FixedU.LocalExchange
public import FixedU.SurfaceMinimum
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Spin
variable {d : Dim} {L : ℕ} [NeZero L] {J C₀ ε : ℝ} {Z : Perturbation d}
  {ψ : Vec d L} {g : TJConf (V d L) → ℝ}
  {u : V d L → Occupation d L → ℝ}

/-- A site receives an equal share of each signed interaction that contains it. -/
lemma mean_in_region (A : Region d L) (f : V d L → ℝ) :
    (Outside.unifSiteLaw d L).mean (fun t => ∑ x ∈ A, f (t+x)) =
      A.card / (torusSites d L : ℝ) * ∑ x, f x := by
  have he (x : V d L) : (∑ t, f (t+x)) = ∑ t, f t := Equiv.sum_comp (Equiv.addRight x) f
  unfold Law.mean Outside.unifSiteLaw
  dsimp only
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [he,Finset.sum_const,nsmul_eq_mul]
  ring

def stripCharge (d : Dim) (C₀ ε : ℝ) := shortFactor d C₀ + ε + (2*d.toNat:ℕ) * 13

theorem mean_interaction (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hu : ∀ t, shiftSigns (d := d) t (u t)) (hp : ψ ∈ projectedSpace (V d L))
    (A : Region d L) :
    let R := polaronR d (4/J)
    (Outside.unifSiteLaw d L).mean (fun t =>
      R^2 * partValue A (terms Z J (pull (shiftO (d := d) t) (u t) ψ))) ≤
      A.card / (torusSites d L:ℝ) * (R^2 * partValue Finset.univ (terms Z J ψ)) +
      stripCharge d C₀ ε * vol d R (exposed d A) * ‖ψ‖^2 := by
  intro R
  let B := exposed d A
  let K := stripCharge d C₀ ε * J * ‖ψ‖^2 * B.card
  let f := share (terms Z J ψ)
  have each (t : V d L) :
      partValue A (terms Z J (pull (shiftO (d := d) t) (u t) ψ)) ≤
        (∑ x ∈ A, f (t+x)) + K := by
    let φ := pull (shiftO (d := d) t) (u t) ψ
    have he (x : V d L) : share (terms Z J φ) x = f (t+x) :=
      share_map (Equiv.addLeft t) (translate_projected (hu t) Z J hp) x
    have hs := part_le_share A _ (terms_empty hA hL ht φ)
    have hb := record_crossing hA hL ht hj hc φ A
    have hn : ‖φ‖ = ‖ψ‖ := pull_norm (hu t) ψ
    rw [hn] at hb
    simp_rw [he] at hs
    exact hs.trans (add_le_add le_rfl hb)
  have h := (Outside.unifSiteLaw d L).mean_le fun t _ => each t
  rw [Law.mean_add,Law.mean_const,mean_in_region A f] at h
  have he : ∑ x, f x = partValue Finset.univ (terms Z J ψ) := by
    unfold f
    rw [share_all _ (terms_empty hA hL ht ψ)]
    simp [partValue]
  rw [he] at h
  rw [Law.mean_scale]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg R)).trans_eq ?_
  have hR : R^2*J = (R^d.toNat)⁻¹ := Absorb.polaronR_sq_mul_exchange d hj
  rw [vol, div_eq_mul_inv (↑(exposed d A).card : ℝ),← hR]
  unfold K B
  ring

def rowCost (f : TJConf (V d L) → ℂ) (x : V d L) : ℝ :=
  ∑ y, if (torusGraph d.toNat L).Adj x y then ordCost (stdSign _) x y f else 0

theorem rowCost_ge (f : TJConf (V d L) → ℂ) (I : Region d L) :
    kinetic d I f ≤ ∑ x ∈ I, rowCost (d := d) f x := by
  rw [kinetic,bonds,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => ?_
  split
  · exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  · exact le_rfl

lemma occ_singletons (I : Region d L) (f : TJConf (V d L) → ℂ) :
    occupation d I f = ∑ x ∈ I, occupation d {x} f := by
  unfold occupation
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_mul,Finset.inter_comm]
  congr 1
  have he (x : V d L) : ((holes η ∩ {x}).card:ℝ) = if x ∈ holes η then 1 else 0 := by
    rw [Finset.inter_comm]
    by_cases hx : x ∈ holes η <;> simp [hx]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2

lemma regional_identity (hj : 0 < J) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hp : ψ ∈ projectedSpace (V d L)) (I : Region d L) (aZ m : ℝ) :
    let R := polaronR d (4/J)
    let f := LocalGauge.gauged g ψ
    localGrandZ Z aZ R m I g ψ =
      R^2 * kinetic d I f - (R^2*m) * occupation d I f +
      R^2 * partValue I (terms Z J ψ) + aZ * vol d R I * ‖ψ‖^2 := by
  intro R f
  have hR : R^2 * J = (R^d.toNat)⁻¹ := Absorb.polaronR_sq_mul_exchange d hj
  rw [localGrandZ,localGrand,LocalGauge.nsq_gauged hg.sq_one hp,local_exchange hp hg,part_formula]
  unfold f vol
  simp only [div_eq_mul_inv,← hR]
  ring

end Spin

end FixedU
