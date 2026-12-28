-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ShiftAverage
public import FixedU.GaugeMove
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

lemma move_row (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {t : V d L} {v : Occupation d L → ℝ} (hv : shiftSigns (d := d) t v)
    (hp : ψ ∈ projectedSpace (V d L)) (x : V d L) :
    rowCost (d := d) (LocalGauge.gauged g (pull (shiftO (d := d) t) v ψ)) x =
      rowCost (d := d) (LocalGauge.gauged g ψ) (t+x) := by
  unfold rowCost
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t) _)
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : (torusGraph d.toNat L).Adj (t+x) (t+y) ↔ (torusGraph d.toNat L).Adj x y := by
    simp [torusGraph,add_assoc]
  simp only [add_left_app (d := d),he]
  split
  · exact translate_ordCost hg hv hp (by assumption)
  · exact rfl

lemma mean_kinetic (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, shiftSigns (d := d) t (u t)) (hp : ψ ∈ projectedSpace (V d L))
    (A : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      kinetic d A (LocalGauge.gauged g (pull (shiftO (d := d) t) (u t) ψ))) ≤
      A.card / (torusSites d L:ℝ) * kinetic d Finset.univ (LocalGauge.gauged g ψ) := by
  rw [kinetic_univ]
  refine le_trans ?_ (mean_in_region A (rowCost (d := d) (LocalGauge.gauged g ψ))).le
  exact Law.mean_le _ fun t _ => (rowCost_ge _ A).trans_eq
    (Finset.sum_congr rfl fun x _ => move_row hg (hu t) hp x)

lemma mean_occupation (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, shiftSigns (d := d) t (u t)) (hp : ψ ∈ projectedSpace (V d L))
    (A : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      occupation d A (LocalGauge.gauged g (pull (shiftO (d := d) t) (u t) ψ))) =
      A.card / (torusSites d L:ℝ) * occupation d Finset.univ (LocalGauge.gauged g ψ) := by
  rw [occ_singletons Finset.univ]
  refine Eq.trans ?_ (mean_in_region A (fun x => occupation d {x} (LocalGauge.gauged g ψ)))
  congr 1
  funext t
  rw [occ_singletons]
  exact Finset.sum_congr rfl fun x _ => translate_vacancy hg (hu t) hp x

lemma fraction_vol (A : Region d L) (R : ℝ) :
    A.card / (torusSites d L : ℝ) * vol d R (Finset.univ : Region d L) = vol d R A := by
  have hn := torusSites_pos_real d (L := L)
  rw [vol,vol,Finset.card_univ,card_site,← show torusSites d L = L ^ d.toNat from rfl,
    ← mul_div_assoc,div_mul_cancel₀ _ hn.ne']

theorem mean_surface (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, shiftSigns (d := d) t (u t)) (hp : ψ ∈ projectedSpace (V d L))
    (A : Region d L) (aZ m : ℝ) :
    let R := polaronR d (4/J)
    (Outside.unifSiteLaw d L).mean (fun t =>
      surfaceZ Z aZ R m A g (pull (shiftO (d := d) t) (u t) ψ)) ≤
      A.card / (torusSites d L:ℝ) * surfaceZ Z aZ R m Finset.univ g ψ +
      stripCharge d C₀ ε * vol d R (exposed d A) * ‖ψ‖^2 := by
  intro R
  have hR : 0 < R := polaronR_pos _ (by positivity)
  have h₁ := Sec1.exchangeDensity_pos d
  have h₂ := Sec1.dim_toReal_pos d
  have hs (t : V d L) : surfaceZ Z aZ R m A g (pull (shiftO (d := d) t) (u t) ψ) ≤
      localGrandZ Z aZ R m A g (pull (shiftO (d := d) t) (u t) ψ) := by
    rw [surface_local ht,LocalGauge.nsq_gauged hg.sq_one (projected_pull t _ hp)]
    exact sub_le_self _ (by positivity)
  refine ((Outside.unifSiteLaw d L).mean_le fun t _ => hs t).trans ?_
  have hI := mean_interaction hA hL ht hj hc hu hp A
  have hK := mul_le_mul_of_nonneg_left (mean_kinetic hg hu hp A) (sq_nonneg R)
  have hV := fraction_vol A R
  rw [surface_torus ht,regional_identity hj hg hp]
  have he (t : V d L) :
      localGrandZ Z aZ R m A g (pull (shiftO (d := d) t) (u t) ψ) =
        R^2 * kinetic d A (LocalGauge.gauged g (pull (shiftO (d := d) t) (u t) ψ)) +
        (-(R^2*m)) * occupation d A (LocalGauge.gauged g (pull (shiftO (d := d) t) (u t) ψ)) +
        R^2 * partValue A (terms Z J (pull (shiftO (d := d) t) (u t) ψ)) +
        aZ * vol d R A * ‖ψ‖^2 := by
    rw [regional_identity hj hg (projected_pull t _ hp),pull_norm (hu t),neg_mul,sub_eq_add_neg]
  simp_rw [he,Law.mean_add,Law.mean_const]
  rw [Law.mean_scale,Law.mean_scale,mean_occupation hg hu hp]
  have hV' : aZ * (A.card / (torusSites d L:ℝ) * vol d R (Finset.univ : Region d L)) * ‖ψ‖^2 =
      aZ * vol d R A * ‖ψ‖^2 := by rw [hV]
  dsimp only at hI
  unfold R at *
  linarith only [hI,hK,hV']

end Spin

end FixedU
