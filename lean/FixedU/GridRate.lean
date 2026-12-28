-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ActiveHoles
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.Outside
variable {d : Dim} {L q r : ℕ} [NeZero L] {J b C₀ ε R : ℝ}
    {I : Region d L} {u : V d L → Kind} {ψ : Vec d L}

def stripCoeff (d : Dim) (ε : ℝ) :=
  stripRate d ε * 3^d.toNat * (2*d.toNat) * 3^(d.toNat-1)

def gridRate (d : Dim) (C₀ ε R : ℝ) (q r : ℕ) :=
  stripCoeff d ε * (r:ℝ)/q +
    shortFactor d C₀ * 2^d.toNat * rhoStarConst d / R^d.toNat +
    2*ε*3^d.toNat

omit [NeZero L] in
lemma strip_scaled (d : Dim) (he : 0 ≤ ε) (hr : 0 < R) (hq : 0 < q) {T B : Region d L}
    (hb : B.card ≤ T.card * 3^d.toNat * (2*d.toNat*r*(3*q)^(d.toNat-1))) :
    stripRate d ε * vol d R B ≤ stripCoeff d ε * (r:ℝ)/q * ((q:ℝ)/R)^d.toNat * T.card := by
  have hc : (B.card:ℝ) ≤ (T.card:ℝ) * 3^d.toNat *
      (2*(d.toNat:ℝ)*r*(3*(q:ℝ))^(d.toNat-1)) := by exact_mod_cast hb
  have hh : 0 ≤ stripRate d ε := by unfold stripRate; positivity
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc
    (pow_nonneg hr.le _)) hh).trans
  unfold stripCoeff
  apply le_of_eq
  rw [div_pow,mul_pow]
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  cases d <;> norm_num [Dim.toNat] <;> field_simp

lemma loss_grid (D : Grid d L q) (hq : 2 ≤ q) (h4 : 4*q ≤ L)
    (hr : 1 ≤ r) (hrq : r ≤ q) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (π : Law (Region d L)) (hi : 0 < π.weight I)
    (hp : ψ ∈ projectedSpace (V d L)) (h1 : ‖ψ‖ = 1)
    (hf : ∀ X, ψ X ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (vacant (d := d) X))
    (hcov : Spin.edgeStrip (d := d) r Iᶜ ⊆ nonVoidZone d L q u) :
    let R := polaronR d (4/J)
    let T := extNonVoidCubes d L q π u
    exteriorLoss d r C₀ ε R Iᶜ (nonVoidZone d L q u) ψ ≤
      gridRate d C₀ ε R q r * width d J q ^ d.toNat * cubeWeight D J (magnitudes ψ) T := by
  intro R T
  have hR : 0 < R := polaronR_pos d (by positivity)
  obtain ⟨hs,hv,_⟩ := covered_grid hq D.divides h4 hr hrq hcov
    (extNonVoidCubes_subset_corners π u) (inter_nonVoidZone_subset_extNonVoidCubes π u hi)
    (Finset.biUnion_subset_biUnion_of_subset_left (enlarged d L q) (extNonVoidCubes_subset_nonVoidCubes π u))
  have hcT : (T.card:ℝ) ≤ cubeWeight D J (magnitudes ψ) T := by
    simpa only [mag_mass hp,h1,one_pow,mul_one] using card_mul_nsq_le_cubeWeight D hj (magnitudes ψ) T
  have hB : 0 ≤ stripCoeff d ε := by unfold stripCoeff stripRate; positivity
  have hS := (strip_scaled d he hR D.positive hs).trans
    (mul_le_mul_of_nonneg_left hcT (by positivity))
  have hV : (↑(Iᶜ ∩ nonVoidZone d L q u).card:ℝ) ≤ (T.card:ℝ) * (3*(q:ℝ))^d.toNat := by
    exact_mod_cast hv
  have hV' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (hV.trans (mul_le_mul_of_nonneg_right hcT (by positivity))) (pow_nonneg hR.le d.toNat))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he)
  have hF : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
  have hH := mul_le_mul_of_nonneg_left (near_holes D hq (by omega) hj π hi hp hf)
    (div_nonneg hF (pow_nonneg hR.le d.toNat))
  unfold exteriorLoss gridRate
  unfold T R at *
  simp only [width,vol,mul_pow,inv_pow,div_eq_mul_inv] at hS hV' hH ⊢
  linarith only [hS,hV',hH]

end FixedU
