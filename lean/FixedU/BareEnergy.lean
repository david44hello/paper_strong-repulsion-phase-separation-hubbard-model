-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.MeasuredReference
public import FixedU.RefDensity
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface GlueAverage

variable {d : Dim} {L h : ℕ} [NeZero L] {J R C₀ ε aZ b m δ ξ : ℝ}
  {Z : Perturbation d} {ψ : Vec d L} {g : TJConf (V d L) → ℝ}

/-- Unperturbed occupation and surface-energy bounds for the reference wave. -/
theorem bare_energy (ht : IsEvenTorusSize L) (hh : h ≤ torusSites d L)
    (hp : ψ ∈ sectorP d L h) (hn : ‖ψ‖ = 1)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hj : 0 < J) (hr : R = polaronR d (4/J))
    (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L) (hc : 0 ≤ C₀)
    (ha : |aZ-exchangeDensity d.toNat| ≤ ε) (hb : 0 ≤ b)
    (hd : holeDensity d L h ≤ cutoff d J (8*b))
    (hm : |R^2*m-kappaConst d| ≤ δ) :
    let Λ := (Finset.univ : Region d L)
    let V := vol d R Λ
    surfaceZ Z aZ R m Λ g ψ ≤ ξ*V →
    occupation d Λ (LocalGauge.gauged g ψ) ≤ rhoStarConst d * V ∧
    surfaceEnergy d R (kappaConst d) Λ (LocalGauge.gauged g ψ) ≤
      (ξ + 2*ε + (δ + shortFactor d C₀ / R^d.toNat)*rhoStarConst d)*V := by
  intro Λ V hs
  have hR : 0 < R := hr.symm ▸ polaronR_pos d (by positivity)
  have hv : 0 < V := volume_pos d L hR
  have hV : V = (torusSites d L:ℝ) * (R^d.toNat)⁻¹ :=
    (vol_univ d L R).trans (div_eq_mul_inv _ _)
  have ho := (fixed_charge_wave ht hh hp hg J).2
  rw [hn,one_pow,mul_one] at ho
  have hcount : (h:ℝ) ≤ rhoStarConst d * V := by
    have he := length_vol d hj
    rw [← hr,Real.rpow_neg hR.le,← dim_cast,Real.rpow_natCast] at he
    change (h:ℝ) / torusSites d L ≤ (1-8*b)*rhoStarConst d * J^densExp d at hd
    rw [← he,div_le_iff₀ (torusSites_pos_real d (L := L)),
      mul_assoc _ ((R^d.toNat)⁻¹),mul_comm ((R^d.toNat)⁻¹),← hV] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Sec1.rhoStarConst_pos d).le (by linarith only [hb])) hv.le)
  refine ⟨ho.trans_le hcount,?_⟩
  have hJ : R^2 * J = (R^d.toNat)⁻¹ :=
    hr.symm ▸ Absorb.polaronR_sq_mul_exchange d hj
  have hz : -(shortFactor d C₀ / R^d.toNat * h + ε*V) ≤
      R^2 * expect (Z.total L) ψ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (abs_le.mp (total_perturbation hA hj hc hL ht hh hp hn)).1 (sq_nonneg R))
    rw [div_eq_mul_inv,hV,← hJ]
    ring
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hm
  have hcost := mul_le_mul_of_nonneg_left hcount
    (show 0 ≤ δ + shortFactor d C₀ / R^d.toNat by unfold shortFactor; positivity)
  have hshift := mul_le_mul_of_nonneg_right (abs_le.mp hm).2 (Nat.cast_nonneg (α := ℝ) h)
  have hbase := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hv.le
  simp only [Λ,V,surfaceZ,all_term,hn,one_pow,mul_one,surfaceEnergy,ho] at hs hz hcost hbase ⊢
  linarith only [hs,hz,hcost,hshift,hbase]

end FixedU
