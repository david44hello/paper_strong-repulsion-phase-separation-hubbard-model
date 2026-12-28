-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.GridRate
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.Outside
variable {d : Dim} {q r : ℕ} {C₀ R ε δ : ℝ}

lemma strip_mono (d : Dim) (he : ε ≤ 1) : stripCoeff d ε ≤ stripCoeff d 1 := by
  have hr : stripRate d ε ≤ stripRate d 1 := by unfold stripRate;linarith
  unfold stripCoeff
  gcongr

lemma grid_small (d : Dim) (hc : 0 ≤ C₀) (hd : 0 < δ) :
    ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 1 ≤ R₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      ∀ R : ℝ, R₀ ≤ R → ∀ q r : ℕ, R ≤ q → (r:ℝ) ≤ Real.sqrt R →
        gridRate d C₀ ε R q r ≤ δ := by
  let A := stripCoeff d 1
  let B := shortFactor d C₀ * 2^d.toNat * rhoStarConst d
  let W := max 1 (max (3*A/δ) (3*B/δ))
  have ha : 0 ≤ A := by unfold A stripCoeff stripRate; positivity
  have hb : 0 ≤ B := by
    have := Sec1.rhoStarConst_pos d
    unfold B shortFactor
    positivity
  have hw : 1 ≤ W := le_max_left _ _
  have hw2 : 1 ≤ W^2 := one_le_pow₀ hw
  refine ⟨min 1 (δ/(6*3^d.toNat)),W^2,by positivity,hw2,?_⟩
  intro ε _ he R hr q r hq hr'
  have hR := hw2.trans hr
  have hv : 0 < R := zero_lt_one.trans_le hR
  have hq' := hv.trans_le hq
  have hs : W ≤ Real.sqrt R := (Real.le_sqrt (by linarith) hv.le).mpr hr
  have hsR : Real.sqrt R ≤ R := (Real.sqrt_le_iff).mpr ⟨hv.le,by nlinarith⟩
  have hpow : Real.sqrt R ≤ R^d.toNat := hsR.trans
    (le_self_pow₀ hR (by cases d <;> decide))
  have h1 : 3*A/δ ≤ Real.sqrt R := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have h2 : 3*B/δ ≤ R^d.toNat := (le_max_right _ _).trans ((le_max_right _ _).trans (hs.trans hpow))
  have h3 := (div_le_iff₀ hd).mp h1
  have h4 := (div_le_iff₀ hd).mp h2
  have ht : stripCoeff d ε * (r:ℝ)/q ≤ δ/3 := by
    apply (div_le_iff₀ hq').mpr
    have ha' := mul_le_mul (strip_mono d (le_min_iff.mp he).1) hr' (Nat.cast_nonneg _) ha
    have hm := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg R)
    rw [mul_right_comm (Real.sqrt R),← sq,Real.sq_sqrt hv.le] at hm
    linarith only [ha',hm,mul_le_mul_of_nonneg_left hq hd.le]
  have hb' : B/R^d.toNat ≤ δ/3 := (div_le_iff₀ (by positivity)).mpr (by linarith only [h4])
  have he' := (le_div_iff₀ (by positivity : (0:ℝ)<6*3^d.toNat)).mp (le_min_iff.mp he).2
  unfold gridRate
  unfold B at hb'
  linarith only [ht,hb',he']

end FixedU
