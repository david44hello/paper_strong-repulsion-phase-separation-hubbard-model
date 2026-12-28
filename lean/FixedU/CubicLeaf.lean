-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The absorption estimates for complex amplitudes.
module

public import FixedU.Section45Z
public import WeakExchange.Absorb
import all WeakExchange.Absorb
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder


namespace Absorb.ZCase
open FixedU HubbardCoexistence.Phys

set_option maxHeartbeats 2000000 in
/-- The schedule, deterministic absorption and final change of units
for the perturbed leaf in three dimensions. -/
theorem leaf_of_section (hall : ∀ C₀ : ℝ, 0 ≤ C₀ → Nonempty (Section45Z C₀)) :
    LeafLawZ .d3 := by
  intro C₀ hc
  obtain ⟨P⟩ := hall C₀ hc
  let d := Dim.d3
  -- Fix `c_*` and `C₂` (via `hot_kinetic_excess` at `M_slope = kappaConst d + 1`) before `b, w, η`:
  let c_star : ℝ := (P.c_T * P.c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
  have hc_T := P.hc_T
  have hc_pay := P.hc_pay
  have hc_star_pos : 0 < c_star := by dsimp only [c_star]; positivity
  let c_hot : ℝ := 1 / (2 * (5 : ℝ) ^ d.toNat)
  have hc_hot_pos : 0 < c_hot := by dsimp only [c_hot]; positivity
  have hM_slope_nn : 0 ≤ kappaConst d + 1 := by
    have := Sec1.kappaConst_pos d; positivity
  obtain ⟨C₂, R_hot, C_hz, hC₂_ge_floor, hR_hot1, hC_hz_pos, hhot_thm⟩ :=
    hot_kinetic_excess d hM_slope_nn P.hCred2 P.hC₂_floor
  have hC₂_ge1 : 1 ≤ C₂ := P.hC₂_floor.trans hC₂_ge_floor
  obtain ⟨C₁,hC₁,inputs⟩ := P.inputs C₂ hC₂_ge_floor
  -- Step 4.1: Choose `b₀ ∈ (0, 1 / 8)` via `step4_b_sublinear` so `61450 * 2 * C₁ * b ≤ (c_* / 4) b^((d-1)/d)`:
  have hKb_pos : 0 < 122900 * C₁ := by linarith
  obtain ⟨b_sub, hb_sub_pos, hb_sub_lt, hb_sub_ineq⟩ :=
    step4_b_sublinear d hKb_pos (show 0 < c_star / 4 by positivity)
  let b₀ : ℝ := min b_sub (P.b_lim / 2)
  have hb₀_pos : 0 < b₀ := lt_min hb_sub_pos (by have := P.hb_lim_pos; positivity)
  have hb₀_lt : b₀ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) hb_sub_lt
  refine ⟨b₀, c_star, hb₀_pos, hb₀_lt, hc_star_pos, ?_⟩
  intro b hb_pos hb_le_b₀
  have hb_lt8 : b < 1 / 8 := lt_of_le_of_lt hb_le_b₀ hb₀_lt
  have hb_le1 : b ≤ 1 := by linarith only [hb_lt8]
  have hb_le_lim : b ≤ P.b_lim :=
    (hb_le_b₀.trans (min_le_right _ _)).trans (by linarith [P.hb_lim_pos])
  have hb_rpow_pos : 0 < b ^ ((d.toReal - 1) / d.toReal) := Real.rpow_pos_of_pos hb_pos _
  have hsurf_b_quarter :
      61450 * (2 * C₁ * b) ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) := by
    have h1 := hb_sub_ineq hb_pos (hb_le_b₀.trans (min_le_left _ _))
    linarith only [h1]
  -- Step 4.2: Choose `w ≥ C₁` so `61450 * (2 * C₁ / w) ≤ (c_* / 4) b^((d-1)/d)`:
  let w : ℝ := max C₁ ((4 * 122900 * C₁) / (c_star * b ^ ((d.toReal - 1) / d.toReal)))
  have hw_ge_C1 : C₁ ≤ w := le_max_left _ _
  have hw_ge1 : 1 ≤ w := hC₁.trans hw_ge_C1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hsurf_w_quarter :
      61450 * (2 * C₁ * (1 / w)) ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) := by
    have hw_hi : (4 * 122900 * C₁) / (c_star * b ^ ((d.toReal - 1) / d.toReal)) ≤ w :=
      le_max_right _ _
    have h1 : 61450 * (2 * C₁ * (1 / w)) = (122900 * C₁) / w := by ring
    rw [h1, div_le_iff₀ hw_pos]
    have hm := mul_le_mul_of_nonneg_left hw_hi
      (show 0 ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) by positivity)
    have hid : ((c_star / 4) * b ^ ((d.toReal - 1) / d.toReal)) *
        ((4 * 122900 * C₁) / (c_star * b ^ ((d.toReal - 1) / d.toReal))) =
        122900 * C₁ := by
      field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
    linarith only [hm, hid]
  -- Step 4.3: Obtain `(ρ, η₀)` at `(C₂, b, w)` and choose `η := η₀`:
  obtain ⟨ρ, η₀, hρ_pos, hρ_half, hη₀_pos, hη_fn⟩ := inputs b hb_pos hb_le_lim w hw_ge_C1
  obtain ⟨Cw, c_cell, s_base, hCw_lo, hc_cell_pos, hs_base1, hM_fn⟩ :=
    hη_fn η₀ hη₀_pos le_rfl
  have hCw_pos : 0 < Cw := lt_of_lt_of_le (by positivity) hCw_lo
  have hC_β := P.hC_β
  let cw_eff : ℝ := min ((P.c_T * c_cell) / (4 * (P.C_β + 1)))
    ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
  have hcw_eff_pos : 0 < cw_eff := lt_min (by positivity) (by positivity)
  -- Step 4.4: Choose `M ≥ 20` via `exists_radius_cutoff` to absorb the outer dyadic tail:
  have htail_eps_pos : 0 < (c_star * b ^ ((d.toReal - 1) / d.toReal)) /
      (147456 * (2 : ℝ) ^ 19 * Cw) := by positivity
  obtain ⟨M, hM20, hM_decay⟩ := exists_radius_cutoff d htail_eps_pos
  have htail_abs :
      147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) := by
    have hm := mul_le_mul_of_nonneg_left hM_decay
      (show 0 ≤ 147456 * (2 : ℝ) ^ 19 * Cw by positivity)
    have hid1 : (147456 * (2 : ℝ) ^ 19 * Cw) *
        (((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M) =
        147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M := by ring
    have hid2 : (147456 * (2 : ℝ) ^ 19 * Cw) *
        ((c_star * b ^ ((d.toReal - 1) / d.toReal)) / (147456 * (2 : ℝ) ^ 19 * Cw)) =
        c_star * b ^ ((d.toReal - 1) / d.toReal) := by
      field_simp [hCw_pos.ne']
    linarith only [hm, hid1, hid2]
  -- Step 4.5: Choose `s₀ ≥ max s_base Cw` satisfying all large-`s₁` absorption thresholds:
  have hCred2 := P.hCred2
  let s₀ : ℝ := max (max s_base Cw)
    (max ((147456 * Cw) / cw_eff)
      (max ((16 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz) / c_hot)
        ((4 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((d.toReal - 1) / d.toReal)))))
  have hs₀_ge_base : max s_base Cw ≤ s₀ := le_max_left _ _
  have hs₀_ge1 : 1 ≤ s₀ := (hs_base1.trans (le_max_left _ _)).trans hs₀_ge_base
  refine ⟨M, s₀, ρ, by omega, hs₀_ge1, hρ_pos, hρ_half, ?_⟩
  -- Step 4.6: Given upper bound `S ≥ s₀`, choose `δ_red, δ_out, δ_β` uniformly on `s₁ ∈ [s₀, S]`:
  intro S hs₀S
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (hs₀_ge1.trans hs₀S)
  have hS_ge1 : 1 ≤ S := hs₀_ge1.trans hs₀S
  have hCred1 := P.hCred1
  have hρ_const := Sec1.rhoStarConst_pos d
  let V_act_S : ℝ := 4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * S ^ d.toNat
  have hV_act_pos : 0 < V_act_S := by dsimp only [V_act_S]; positivity
  let t_min_S : ℝ := min (b / 72) (1 / (64 * rhoStarConst d * S ^ d.toNat))
  have ht_min_pos : 0 < t_min_S := lt_min (by positivity) (by positivity)
  let C_t_S : ℝ := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * S ^ (d.toNat - 1) *
    (1 + 3 / t_min_S) * ((3 : ℝ) ^ d.toNat + 2)
  have hCt_S_pos : 0 < C_t_S := by dsimp only [C_t_S]; positivity
  let target_pay : ℝ := c_star * b ^ ((d.toReal - 1) / d.toReal)
  have htarget_pos : 0 < target_pay := by dsimp only [target_pay]; positivity
  let δ_red : ℝ := min (1 / 2) ((target_pay / 3) / ((P.C_red1 + 1) * S ^ d.toNat * V_act_S))
  have hδ_red_pos : 0 < δ_red := lt_min (by norm_num) (by positivity)
  have hδ_red_half : δ_red ≤ 1 / 2 := min_le_left _ _
  let δ_out : ℝ := (target_pay / 3) / (C_t_S * V_act_S)
  have hδ_out_pos : 0 < δ_out := by dsimp only [δ_out]; positivity
  let δ_β : ℝ := (target_pay / 3) / (cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat)
  have hδ_β_pos : 0 < δ_β := by dsimp only [δ_β]; positivity
  -- Obtain `R₀_in` from Section 4–5 and `R_slope` from `rescaled_slope_le_kappa_add_one`:
  obtain ⟨ε_in, R₀_in, hε_in, hR₀_in1, hR_fn⟩ :=
    hM_fn M hM20 S (hs₀_ge_base.trans hs₀S) δ_red δ_out δ_β
      hδ_red_pos hδ_red_half hδ_out_pos hδ_β_pos
  obtain ⟨ε_slope,R_slope,hε_slope,_hR_slope1,hslope_bound⟩ :=
    Marginal.shifted_scale d (by positivity : 0 < 8*b) (by linarith) hc one_pos one_pos
  have hA := P.hA
  let R₀ : ℝ := max (max R₀_in (max R_hot R_slope))
    ((4 * 61450 * d.toReal * P.A + 1) / (c_star * b ^ ((d.toReal - 1) / d.toReal)))
  have hR₀_ge1 : 1 ≤ R₀ := (hR₀_in1.trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨min ε_in ε_slope,R₀,lt_min hε_in hε_slope,hR₀_ge1,?_⟩
  intro J hJ hR₀_le q hq hperiod hs₁_Icc Z hZ e hel hconv m hm_supp
  set R := polaronR d (4 / J)
  set s₁ := width d J q
  have hR_ge_in : R₀_in ≤ R :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hR₀_le
  have hR_ge_hot : R_hot ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR₀_le
  have hR_ge_slope : R_slope ≤ R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR₀_le
  have hR1 : 1 ≤ R := hR₀_ge1.trans hR₀_le
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hs₁_lo : s₀ ≤ s₁ := hs₁_Icc.1
  have hs₁_hi : s₁ ≤ S := hs₁_Icc.2
  have hs₁_ge1 : 1 ≤ s₁ := hs₀_ge1.trans hs₁_lo
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁_ge1
  have hs₁_Icc_base : s₁ ∈ Set.Icc (max s_base Cw) S :=
    ⟨hs₀_ge_base.trans hs₁_lo, hs₁_hi⟩
  have hs₁_Cw : Cw ≤ s₁ := (le_max_right _ _).trans hs₁_Icc_base.1
  have hq_eq : (q : ℝ) = s₁ * R := by
    dsimp only [s₁, width, R]
    exact (div_mul_cancel₀ _ hR_pos.ne').symm
  have h21 : 21 * w * R ≤ (q : ℝ) := by
    rw [hq_eq]
    have h1 : 21 * w ≤ 1000 * w := by linarith only [hw_pos]
    have h2 : 21 * w ≤ s₁ := (h1.trans hCw_lo).trans hs₁_Cw
    exact mul_le_mul_of_nonneg_right h2 hR_pos.le
  have hRq : 4 * R ≤ (q : ℝ) := by
    have h1 : 4 * R ≤ 21 * w * R := by nlinarith only [hw_ge1, hR_pos]
    exact h1.trans h21
  have hsl := hslope_bound hJ (min_le_right ε_in ε_slope) hR_ge_slope Z hZ e hel m hm_supp
  have hm_res_le : R ^ 2 * m ≤ kappaConst d + 1 :=
    (sub_le_iff_le_add'.mp (abs_le.mp hsl.2.1).2)
  have hp : 0 ≤ pressure e (cutoff .d3 J (8*b)) m := by
    have h := mul_nonneg hsl.2.2.2.2.1.1 hJ.le
    rwa [div_mul_cancel₀ _ hJ.ne'] at h
  -- Verify the four deterministic absorption conditions at `(b, w, M, s₁, R, δ_red, δ_out, δ_β)`:
  have hs₁_hot :
      16 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz ≤ c_hot * s₁ := by
    have h1 : (16 * c_star * ((3 : ℝ) ^ d.toNat + 2) * C_hz) / c_hot ≤ s₁ :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs₁_lo
    have hm := (div_le_iff₀ hc_hot_pos).mp h1
    linarith only [hm]
  have hcharge_abs : 147456 * Cw ≤ cw_eff * s₁ := by
    have h1 : (147456 * Cw) / cw_eff ≤ s₁ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs₁_lo
    have hm := (div_le_iff₀ hcw_eff_pos).mp h1
    linarith only [hm]
  have hsurf_s1_quarter :
      61450 * (4 * P.C_red2 / s₁) ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) := by
    rcases P.hCred2.eq_or_lt with h0 | hpos_c2
    · rw [← h0]; simp; positivity
    · have h1 : (4 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((d.toReal - 1) / d.toReal)) ≤ s₁ :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs₁_lo
      have hrew : 61450 * (4 * P.C_red2 / s₁) = (61450 * 4 * P.C_red2) / s₁ := by ring
      rw [hrew, div_le_iff₀ hs₁_pos]
      have hm := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) by positivity)
      have hid : ((c_star / 4) * b ^ ((d.toReal - 1) / d.toReal)) *
          ((4 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((d.toReal - 1) / d.toReal))) =
          61450 * 4 * P.C_red2 := by
        field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
      linarith only [hm, hid]
  have hsurf_R_quarter :
      61450 * (d.toReal * P.A / R) ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) := by
    have h1 : (4 * 61450 * d.toReal * P.A + 1) /
        (c_star * b ^ ((d.toReal - 1) / d.toReal)) ≤ R :=
      (le_max_right _ _).trans hR₀_le
    have hrew : 61450 * (d.toReal * P.A / R) = (61450 * d.toReal * P.A) / R := by ring
    rw [hrew, div_le_iff₀ hR_pos]
    have hm := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (c_star / 4) * b ^ ((d.toReal - 1) / d.toReal) by positivity)
    have hid : ((c_star / 4) * b ^ ((d.toReal - 1) / d.toReal)) *
        ((4 * 61450 * d.toReal * P.A + 1) / (c_star * b ^ ((d.toReal - 1) / d.toReal))) =
        61450 * d.toReal * P.A + 1 / 4 := by
      field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
    linarith only [hm, hid]
  have hsurf_abs :
      61450 * (2 * C₁ * (1 / w + b) + 4 * P.C_red2 / s₁ + d.toReal * P.A / R) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) := by
    have hexp : 61450 * (2 * C₁ * (1 / w + b) + 4 * P.C_red2 / s₁ + d.toReal * P.A / R) =
        61450 * (2 * C₁ * (1 / w)) + 61450 * (2 * C₁ * b) +
          61450 * (4 * P.C_red2 / s₁) + 61450 * (d.toReal * P.A / R) := by ring
    linarith only [hexp, hsurf_w_quarter, hsurf_b_quarter, hsurf_s1_quarter, hsurf_R_quarter]
  have hdelta_abs :
      let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
      let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
        (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
      let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
        cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
      (P.C_red1 * δ_red * s₁ ^ d.toNat *
        (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) + C_err) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) := by
    intro t_thresh C_t C_err
    have hs_pow_le : s₁ ^ d.toNat ≤ S ^ d.toNat := pow_le_pow_left₀ hs₁_pos.le hs₁_hi _
    have hs_p1_le : s₁ ^ (d.toNat - 1) ≤ S ^ (d.toNat - 1) :=
      pow_le_pow_left₀ hs₁_pos.le hs₁_hi _
    have hs_p1_ge1 : (1 : ℝ) ≤ s₁ ^ (d.toNat - 1) := one_le_pow₀ hs₁_ge1
    have hV_le : 4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat ≤ V_act_S := by
      dsimp only [V_act_S]; linarith only [hs_pow_le]
    have ht_ge : t_min_S ≤ t_thresh := by
      refine min_le_min le_rfl ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hs_pow_le (by positivity))
    have ht_pos : 0 < t_thresh := lt_of_lt_of_le ht_min_pos ht_ge
    have hCt_le : C_t ≤ C_t_S := by
      dsimp only [C_t, C_t_S]
      have hdiv : 1 + 3 / t_thresh ≤ 1 + 3 / t_min_S :=
        add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) ht_min_pos ht_ge)
      have hm1 := mul_le_mul hs_p1_le hdiv (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1
        (show 0 ≤ 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ (3 : ℝ) ^ d.toNat + 2 by positivity)
      linarith [show (4 * c_star * b ^ ((d.toReal - 1) / d.toReal) *
          (s₁ ^ (d.toNat - 1) * (1 + 3 / t_thresh))) * ((3 : ℝ) ^ d.toNat + 2) =
        4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
          (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2) by ring,
        show (4 * c_star * b ^ ((d.toReal - 1) / d.toReal) *
          (S ^ (d.toNat - 1) * (1 + 3 / t_min_S))) * ((3 : ℝ) ^ d.toNat + 2) =
        4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * S ^ (d.toNat - 1) *
          (1 + 3 / t_min_S) * ((3 : ℝ) ^ d.toNat + 2) by ring]
    have hd1 : P.C_red1 * δ_red * s₁ ^ d.toNat *
        (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) ≤ target_pay / 3 := by
      have hδr : δ_red ≤ (target_pay / 3) / ((P.C_red1 + 1) * S ^ d.toNat * V_act_S) :=
        min_le_right _ _
      have ha : P.C_red1 ≤ P.C_red1 + 1 := by linarith
      have hprod1 : P.C_red1 * s₁ ^ d.toNat ≤ (P.C_red1 + 1) * S ^ d.toNat :=
        mul_le_mul ha hs_pow_le (by positivity) (by positivity)
      have hprod2 : (P.C_red1 * s₁ ^ d.toNat) *
          (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) ≤
          ((P.C_red1 + 1) * S ^ d.toNat) * V_act_S :=
        mul_le_mul hprod1 hV_le (by positivity) (by positivity)
      calc
        P.C_red1 * δ_red * s₁ ^ d.toNat *
            (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat)
          = δ_red * ((P.C_red1 * s₁ ^ d.toNat) *
              (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat)) := by ring
        _ ≤ ((target_pay / 3) / ((P.C_red1 + 1) * S ^ d.toNat * V_act_S)) *
              (((P.C_red1 + 1) * S ^ d.toNat) * V_act_S) :=
            mul_le_mul hδr hprod2 (by positivity) (by positivity)
        _ = target_pay / 3 := by
            have hne1 : P.C_red1 + 1 ≠ 0 := by positivity
            have hne2 : S ^ d.toNat ≠ 0 := by positivity
            field_simp [hne1, hne2, hV_act_pos.ne']
    have hd2 : C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out ≤
        target_pay / 3 := by
      have hprod : C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) ≤
          C_t_S * V_act_S :=
        mul_le_mul hCt_le hV_le (by positivity) hCt_S_pos.le
      calc
        C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out
          ≤ (C_t_S * V_act_S) * δ_out := mul_le_mul_of_nonneg_right hprod hδ_out_pos.le
        _ = target_pay / 3 := by
            dsimp only [δ_out]
            field_simp [hCt_S_pos.ne', hV_act_pos.ne']
    have hd3 : cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β = target_pay / 3 := by
      dsimp only [δ_β]
      have hMne : ((2 : ℝ) * M + 1) ^ d.toNat ≠ 0 := by positivity
      field_simp [hcw_eff_pos.ne', hMne]
    have hsum_d : P.C_red1 * δ_red * s₁ ^ d.toNat *
        (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) + C_err ≤ target_pay := by
      dsimp only [C_err]
      linarith only [hd1, hd2, hd3]
    refine hsum_d.trans ?_
    dsimp only [target_pay]
    calc c_star * b ^ ((d.toReal - 1) / d.toReal)
        = (c_star * b ^ ((d.toReal - 1) / d.toReal)) * 1 := (mul_one _).symm
      _ ≤ (c_star * b ^ ((d.toReal - 1) / d.toReal)) * s₁ ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_left hs_p1_ge1 (by positivity)

  obtain ⟨aZ,haZ,hhL⟩ := hR_fn J hJ hR_ge_in q hq hperiod hs₁_Icc_base Z
    (Perturbation.increase hJ hZ (min_le_left _ _)) e hel hconv m hm_supp
  apply plan_of_regional hJ hb_pos haZ
  intro ξ hξ
  filter_upwards [hhL ξ hξ] with L hL_sec45
  intro inst hEven hd hqL
  let D := symGrid d L q hd hqL
  unfold RegionBound
  intro _ u hread h hh ψ hψ h1 hfits v hv
  let g := LocalGauge.gauged v ψ
  have hL3 : 3 ≤ L := by have := hEven.1; omega
  have hg_nsq : nsq g = 1 := by
    unfold g
    rw [LocalGauge.nsq_gauged hv.sq_one hψ.1,h1,one_pow]
  have hg_adm : D.complexAllowed J b M u g := by
    refine ⟨?_,hread⟩
    intro η hn a ha
    rw [← vac_emb]
    exact hfits (emb η) (fun hz => hn (by simp [g,LocalGauge.gauged,hz])) _ ha
  obtain ⟨n_σ,W,μ,K,T,β,π_σ,p_raw,p_trunc,π_I,p_rep,G,H,
    ε_star,ξ_glue,ξ_red,ξ_one,ξ_T,hε_star,hξ_one,hξ_T,hξ_sum,hT,hσ,hcol⟩ :=
    hL_sec45 hEven D h hh u ψ v hψ h1 hv hg_adm
  have hhot_g : ∀ r : Radii M,
      (∀ S_ψ : Finset (Sites d L), S_ψ ⊆ hotZone d L q M R C₂ u g r.1 →
        let Ur := hotCore d L q M R C₂ u g r.1
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u g r.1, fiveEnergy d R q g Q ≤
          weightedKinetic d R (psiTildeHot q Ur) g -
            (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) g -
            P.C_red2 * width d J q ^ (d.toNat - 2) * cubeWeight D J g S_ψ) ∧
      (cubeWeight D J g (hotZone d L q M R C₂ u g r.1) ≤
        C_hz * (width d J q ^ d.toNat)⁻¹ *
          ∑ Q ∈ hotCubesAt d L q M R C₂ u g r.1, fiveEnergy d R q g Q) := by
    intro r
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    refine ⟨fun S_ψ hS => ?_, ?_⟩
    · exact (hhot_thm hL3 hr_lo (by omega : r.1 + 10 ≤ M) D hJ hb_le1 hm_res_le
        hR_ge_hot hs₁_ge1 hg_adm hS).1
    · exact (hhot_thm hL3 hr_lo (by omega : r.1 + 10 ≤ M) D hJ hb_le1 hm_res_le
        hR_ge_hot hs₁_ge1 hg_adm (Finset.Subset.refl _)).2

  have hres := absorb_deterministic_rescaled D W K hM20 hJ rfl hR1 hw_ge1
    hRq h21 P.hA hb_pos hb_le1 hp (by linarith [hC₁]) hC₂_ge1 hCw_pos.le
    P.hC_β hC_hz_pos P.hCred1 P.hCred2 P.hc_T P.hc_pay hc_cell_pos hc_hot_pos
    hδ_red_pos.le hδ_red_half hδ_out_pos.le hδ_β_pos.le hε_star hξ_one hξ_T
    hg_adm hg_nsq hT hσ hcol hhot_g hs₁_hot hsurf_abs hcharge_abs htail_abs hdelta_abs
  have hcancel : R^2 * (2*gain d J b c_star q) =
      c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat-1) := by
    change R^2 * (2 * (_ / (2*R^2))) = _
    unfold s₁
    field_simp
  rw [hcancel,← payment_gauged D J u hv hψ.1]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hξ_sum
    (show 0 ≤ vol d R (Finset.univ : Region d L) by unfold vol; positivity)) _).trans hres

end Absorb.ZCase
end WeakExchange
