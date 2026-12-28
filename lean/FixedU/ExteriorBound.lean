-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.StripCut
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] {J C₀ ε : ℝ} {Z : Perturbation d}

def activeGrand (d : Dim) {L : ℕ} [NeZero L] (R m : ℝ) (E Y : Region d L)
    (f : TJConf (V d L) → ℂ) :=
  R^2 * Outside.kineticTouching d E f - R^2 * m * occupation d E f +
    exchangeDensity d.toNat * vol d R (E ∩ Y) - singlets d (E ∩ Y) f / R^d.toNat

def stripRate (d : Dim) (ε : ℝ) :=
  2 * (ε + (2*d.toNat : ℕ) * 13) + (2*d.toNat : ℕ)

def exteriorLoss (d : Dim) {L : ℕ} [NeZero L] (r : ℕ) (C₀ ε R : ℝ)
    (E Y : Region d L) (ψ : Vec d L) :=
  stripRate d ε * vol d R (Spin.edgeStrip (d := d) r (E \ Y)) +
  shortFactor d C₀ / R^d.toNat *
    (∑ x ∈ expandTwo (d := d) (E ∩ Y), vacancyMean (d := d) ψ x) +
  2 * ε * vol d R (E ∩ Y)

lemma vol_split (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (E Y : Region d L) :
    vol d R E = vol d R (E \ Y) + vol d R (E ∩ Y) := by
  unfold vol
  rw [← add_div,← Nat.cast_add,Finset.card_sdiff_add_card_inter]

/-- First step of the exterior reduction in Proposition 3.6. All kinetic
bonds meeting E and the original hole count are retained. In particular
the fixed error has no contribution proportional to the filled volume. -/
theorem exterior_bound (hA : Z.Admissible J C₀ ε) (hj : 0 < J) (hc : 0 ≤ C₀)
    (he : 0 ≤ ε) (hR : 1 ≤ polaronR d (4/J)) :
    let R := polaronR d (4/J)
    let r := max 1 Z.range
    ∃ aZ, Spin.ExchangeLimit Z J aZ ∧ |aZ - exchangeDensity d.toNat| ≤ ε ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
    ∀ E Y : Region d L, Spin.edgeStrip (d := d) r E ⊆ Y →
    ∀ ψ ∈ projectedSpace (V d L), ‖ψ‖ = 1 →
    Perturbation.noVacancy (d := d) (E \ Y) ψ → ∀ m : ℝ,
      activeGrand d R m E Y (LocalGauge.gauged g ψ) - exteriorLoss d r C₀ ε R E Y ψ -
        η * vol d R (Finset.univ : Region d L) ≤ exteriorGrandZ Z aZ R m E g ψ := by
  intro R r
  let W := {Z with range := r}
  have hw : W.Admissible J C₀ ε := widen_range hA hR
  have hr : 1 ≤ r := le_max_left _ _
  have hpR : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨aZ,ha,hb,hf⟩ := filled_comparison hw hj hc he hr
  refine ⟨aZ,ha,hb,?_⟩
  intro η hη
  filter_upwards [hf η hη,eventually_gt_atTop (2*r)] with L hfill hL
  intro inst ht g hg E Y hs ψ hp h1 hn m
  let f := LocalGauge.gauged g ψ
  let B := Spin.edgeStrip (d := d) r (E \ Y)
  have hnorm : nsq f = 1 := by rw [LocalGauge.nsq_gauged hg.sq_one hp,h1,one_pow]
  have hsing := singlet_local_cut E Y f
  rw [hnorm,mul_one] at hsing
  have hsing' := div_le_div_of_nonneg_right
    (hsing.trans (add_le_add le_rfl (boundary_strip hr _))) (pow_nonneg hpR.le d.toNat)
  have hchange := exterior_change hw hL ht hj hc E Y (protected_by_collar hs) hp h1
  have hpow : R^(-d.toReal) = (R^d.toNat)⁻¹ := by
    rw [Real.rpow_neg hpR.le,← dim_cast,Real.rpow_natCast]
  change R^2 * |touchZ Z E ψ - Spin.localZ Z (E \ Y) ψ| ≤
      shortFactor d C₀ * R^(-d.toReal) *
        (∑ x ∈ expandTwo (d := d) (E ∩ Y), vacancyMean (d := d) ψ x) +
      ε * (R^(-d.toReal) * (E ∩ Y).card) at hchange
  rw [hpow] at hchange
  have hneg := (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg R)).trans hchange
  have hfi := hfill ht g hg (E \ Y) ψ hp hn h1
  change singlets d (E \ Y) f / R^d.toNat - R^2 * Spin.localZ Z (E \ Y) ψ ≤
    aZ * vol d R (E \ Y) + 2 * (ε + (2*d.toNat : ℕ) * 13) * vol d R B +
      η * vol d R (Finset.univ : Region d L) at hfi
  have hlow := mul_le_mul_of_nonneg_right (abs_le.mp hb).1
    (show 0 ≤ vol d R (E ∩ Y) by unfold vol; positivity)
  rw [exteriorGrandZ,Outside.exteriorGrand,hnorm,h1,one_pow]
  have hv := congrArg (fun t => aZ * t) (vol_split d R E Y)
  unfold activeGrand exteriorLoss stripRate
  simp only [vol,div_eq_mul_inv] at hlow hfi hv hsing' ⊢
  unfold B f at *
  linarith only [hlow,hfi,hv,hsing',hneg]

end FixedU
