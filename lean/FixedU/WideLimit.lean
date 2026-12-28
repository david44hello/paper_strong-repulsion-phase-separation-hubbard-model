-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ShiftedScale
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
namespace Marginal.WideCost

private lemma sea_lower_window {σ : ℝ} (hσ : 0 < σ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ μ : ℝ,
        kappaConst .d2 - τ ≤ μ →
        seaBulkDefect .d2 L R μ ≤ σ := by
  obtain ⟨R₀,d,h₀,hd,h⟩ := seaBulkDefect_eventually_le .d2 hσ
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have h₁ : |kappaConst .d2 - d - kappaConst .d2| ≤ d := by rw [abs_le]; constructor <;> linarith
  obtain ⟨N,_,hN⟩ := h R _ hR h₁
  filter_upwards [eventually_ge_atTop N] with L hL
  intro _ μ hμ
  refine le_trans ?_ (hN L hL)
  have hr := h₀.trans hR
  apply max_le_max le_rfl
  refine sub_le_sub_left ?_ _
  unfold seaBulkDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun _ _ => max_le_max le_rfl (sub_le_sub hμ le_rfl)

private lemma shift_correction_small (C₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop,
      |shortFactor .d2 C₀ / R ^ Dim.d2.toNat| ≤ a := by
  filter_upwards
    [eventually_ge_atTop (max (1 : ℝ) (|shortFactor .d2 C₀| / a))]
    with R hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRa : |shortFactor .d2 C₀| / a ≤ R :=
    (le_max_right _ _).trans hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR2 : 0 < R ^ 2 := pow_pos hRp 2
  have hRR : R ≤ R ^ 2 := by nlinarith
  change |shortFactor .d2 C₀ / R ^ 2| ≤ a
  rw [abs_div, abs_of_pos hR2]
  apply (div_le_iff₀ hR2).2
  calc
    |shortFactor .d2 C₀| ≤ R * a := (div_le_iff₀ ha).mp hRa
    _ ≤ R ^ 2 * a := mul_le_mul_of_nonneg_right hRR ha.le
    _ = a * R ^ 2 := mul_comm _ _

theorem uniform_shift {C₀ w δ : ℝ} (_hc : 0 ≤ C₀) (hw : 0 < w) (hd : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ m : ℝ,
        |R^2*m-kappaConst .d2| ≤ δ₀ →
        |shifted .d2 R m C₀-kappaConst .d2| ≤ δ ∧
        seaBulkDefect .d2 L R (shifted .d2 R m C₀) ≤ 1/w^2 := by
  have hσ : 0 < 1 / w ^ 2 := one_div_pos.mpr (pow_pos hw 2)
  obtain ⟨τ, hτ, hsea⟩ := sea_lower_window hσ
  let a : ℝ := min δ τ / 2
  have ha : 0 < a := half_pos (lt_min hd hτ)
  have hδ₀a : min 1 a ≤ a := min_le_right _ _
  refine ⟨min 1 a, lt_min zero_lt_one ha, min_le_left _ _, ?_⟩
  filter_upwards [hsea, shift_correction_small C₀ ha] with R hsea hcorr
  filter_upwards [hsea] with L hL
  intro inst m hm
  have hshift :
      |shifted .d2 R m C₀ - kappaConst .d2| ≤ min δ τ := by
    calc
      |shifted .d2 R m C₀ - kappaConst .d2| =
          |(R ^ 2 * m - kappaConst .d2) -
            shortFactor .d2 C₀ / R ^ Dim.d2.toNat| := by
              unfold shifted
              congr 1
              ring
      _ ≤ |R ^ 2 * m - kappaConst .d2| +
          |shortFactor .d2 C₀ / R ^ Dim.d2.toNat| := abs_sub _ _
      _ ≤ min 1 a + a := add_le_add hm hcorr
      _ ≤ min δ τ := by
        dsimp [a] at hδ₀a ⊢
        linarith
  have hlo : kappaConst .d2 - τ ≤ shifted .d2 R m C₀ := by
    have h := (abs_le.mp (hshift.trans (min_le_right δ τ))).1
    linarith
  exact ⟨hshift.trans (min_le_left δ τ), hL _ hlo⟩

end Marginal.WideCost

end FixedU
