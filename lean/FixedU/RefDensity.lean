-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefEmpty
public import FixedU.ReferenceLoad
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage
namespace Marginal.RefCells
variable {d : Dim} {L q m l k h : ℕ} [NeZero L] {R w τ η η' A ς ζ J b ξ : ℝ}
  {S O : Region d L} {g : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}


/-- Phase-correct translations of the physical reference state. -/
def ensemble (g : TJConf (V d L) → ℝ) (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (φ : Recorded d L k) : Family d L k :=
  fun t => amplitudes g (φ.shift hu t).ψ

theorem reference_density (hL : IsEvenTorusSize L) (hr : 0 < R) (hh : h ≤ torusSites d L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    {φ : Vec d L} (hp : φ ∈ sectorP d L h) (hn : ‖φ‖ = 1) (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      occupation d Y (ensemble g hu (Recorded.pure φ hp.1 hn) t)) =
      vol d R Y * (holeDensity d L h * R^d.toNat) := by
  have ho := (fixed_charge_wave hL hh hp hg 0).2
  rw [hn,one_pow,mul_one] at ho
  simp_rw [← occupation_register,Fintype.sum_unique]
  change (Outside.unifSiteLaw d L).mean (fun t =>
    occupation d Y (LocalGauge.gauged g (Spin.pull (Spin.shiftO (d := d) t) (u t) φ))) = _
  rw [Spin.mean_occupation hg hu hp.1,ho,vol,holeDensity]
  have hN := torusSites_pos_real d (L := L)
  field_simp

omit [NeZero L] in
lemma density_lower (hj : 0 < J) (hr : R = polaronR d (4/J))
    (he : ξ * R^d.toNat ≤ b * rhoStarConst d)
    (hlo : cutoff d J (8*b) - ξ ≤ holeDensity d L h) :
    (1-9*b)*rhoStarConst d ≤ holeDensity d L h * R^d.toNat := by
  have hr' : 0 < R := hr.symm ▸ polaronR_pos d (by positivity)
  have hv := length_vol d hj
  rw [← hr,show d.toReal = (d.toNat:ℝ) by cases d <;> norm_num [Dim.toReal,Dim.toNat],
      Real.rpow_neg hr'.le,Real.rpow_natCast] at hv
  change (1-8*b)*rhoStarConst d * J^densExp d - ξ ≤ _ at hlo
  rw [← hv] at hlo
  have h' := mul_le_mul_of_nonneg_right hlo (pow_nonneg hr'.le d.toNat)
  rw [sub_mul,mul_assoc _ (R^d.toNat)⁻¹,inv_mul_cancel₀ (by positivity : R^d.toNat ≠ 0),mul_one] at h'
  linarith only [he,h']

end Marginal.RefCells

end FixedU
