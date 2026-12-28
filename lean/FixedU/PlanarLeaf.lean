-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Planar estimates for complex states adapted from SquareTJ.Leaf2D.
module

public import FixedU.PlanarAbsorb
import all WeakExchange.Absorb
public import FixedU.Section45Z
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb.ZCase

open Filter Topology SquareTJ SquareTJ.PlanarZ FixedU
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators ComplexOrder

/-- Planar quantifier-level Section 7 package for Section 8 (`Proof of Proposition 2.1`),
respecting the exact [K] constant order `b, w, η, M, s₁ ∈ [s₀, S], δ, n₀, τ₀, R, L`. -/
structure Section7Z (C₀ : ℝ) where
  b_lim : ℝ
  c_T : ℝ
  c_pay : ℝ
  A : ℝ
  C₂_floor : ℝ
  C_β : ℝ
  C_red1 : ℝ
  C_red2 : ℝ
  C_red3 : ℝ
  c_D : ℝ
  hb_lim_pos : 0 < b_lim
  hb_lim_lt : b_lim ≤ 1 / 8
  hc_T : 0 < c_T
  hc_pay : 0 < c_pay
  hA : 0 ≤ A
  hC₂_floor : 1 ≤ C₂_floor
  hC_β : 0 ≤ C_β
  hCred1 : 0 ≤ C_red1
  hCred2 : 0 ≤ C_red2
  hCred3 : 0 ≤ C_red3
  hc_D : 0 < c_D
  inputs :
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (b : ℝ), 0 < b → b ≤ b_lim →
    ∀ (w : ℝ), C₁ ≤ w →
      ∃ (ρ η₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
        ∀ (η : ℝ), 0 < η → η ≤ η₀ →
          ∃ (Cw c_cell s_base : ℝ), 1000 * w ≤ Cw ∧ 0 < c_cell ∧ 1 ≤ s_base ∧
            ∀ (M : ℕ), 20 ≤ M →
            ∀ (S : ℝ), max s_base Cw ≤ S →
            ∀ (δ_red δ_out δ_β : ℝ), 0 < δ_red → δ_red ≤ 1 / 2 → 0 < δ_out → 0 < δ_β →
              ∃ ε R₀ : ℝ, 0 < ε ∧ 1 ≤ R₀ ∧
                ∀ (J : ℝ), 0 < J → R₀ ≤ polaronR .d2 (4 / J) →
                ∀ (q : ℕ), 0 < q → CorrectPeriod (polaronR .d2 (4 / J)) ρ q →
                  width .d2 J q ∈ Set.Icc (max s_base Cw) S →
                ∀ Z : Perturbation .d2, Z.Admissible J C₀ ε →
                ∀ e : ℝ → ℝ, HasLimit .d2 (Z.excess J) e → ConvexOn ℝ (Set.Icc 0 1) e →
                ∀ (m : ℝ), Supports e (cutoff .d2 J (8 * b)) m →
                ∃ aZ, Spin.ExchangeLimit Z J aZ ∧
                ∀ (ξ_tot : ℝ), 0 < ξ_tot →
                  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
                  ∀ (D : Grid .d2 L q), ∀ h ≤ torusSites .d2 L,
                  ∀ (u : Sites .d2 L → Kind) (ψ : Vec .d2 L) (v : TJConf (V .d2 L) → ℝ),
                    ψ ∈ sectorP .d2 L h → ‖ψ‖ = 1 → IsLocalGauge (torusGraph 2 L) v →
                    let g := LocalGauge.gauged v ψ
                    D.complexAllowed J b M u g →
                    let R := polaronR .d2 (4 / J)
                    ∃ (n_σ : ℕ) (W : Window) (μ : ℝ)
                      (K : Fin n_σ → Cells .d2 L R w)
                      (T : Pair .d2 L → Sites .d2 L → ℝ)
                      (β D_pos : Sites .d2 L → ℝ) (π_σ : Law (Fin n_σ))
                      (p_raw p_trunc : Fin n_σ → Pair .d2 L)
                      (π_I : Radii M → Law (Region .d2 L))
                      (p_rep : Radii M → Fin n_σ → Region .d2 L → Pair .d2 L)
                      (G H : Radii M → ℝ) (ε_star ξ_glue ξ_red ξ_one ξ_T : ℝ),
                      (∀ a, 0 ≤ D_pos a) ∧
                      (1 - δ_red) * ε_star ≤ δ_red / 4 ∧
                      0 ≤ ξ_one ∧ 0 ≤ ξ_T ∧
                      ξ_glue + ξ_red + ξ_one + ξ_T ≤ ξ_tot ∧
                      CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T ∧
                      ComplexSpinLaw D K J b η C₂ C_β δ_out δ_β M u g β π_σ p_raw p_trunc ∧
                      ∀ r : Radii M,
                        RadiusCollarInput2D D W K J b m
                          (pressure e (cutoff .d2 J (8 * b)) m)
                          μ η A C₁ C₂ Cw C_red1 C_red2 C_red3 c_D δ_red ε_star
                          ξ_glue ξ_red ξ_one M r.1 u g β D_pos π_σ p_trunc (π_I r) (p_rep r)
                          (G r) (H r) (localGrandZ Z aZ R m Finset.univ v ψ)


set_option maxHeartbeats 2000000 in
/-- Final rescaling with a common choice of constants across all label depths. -/
theorem planar_leaf_of_section (hall : ∀ C₀ : ℝ, 0 ≤ C₀ → Nonempty (Section7Z C₀)) :
    LeafLawZ .d2 := by
  intro C₀ hc
  obtain ⟨P⟩ := hall C₀ hc
  let d := Dim.d2
  let c_star : ℝ := (P.c_T * P.c_pay) / 160
  have hc_T := P.hc_T
  have hc_pay := P.hc_pay
  have hc_D := P.hc_D
  have hc_star_pos : 0 < c_star := by dsimp only [c_star]; positivity
  let c_hot : ℝ := 1 / 50
  have hc_hot_pos : 0 < c_hot := by norm_num [c_hot]
  have hM_slope_nn : 0 ≤ kappaConst d + 1 := by
    have := Sec1.kappaConst_pos d; positivity
  obtain ⟨C₂, R_hot, C_hz, hC₂_ge_floor, hR_hot1, hC_hz_pos, hhot_thm⟩ :=
    hot_kinetic_excess d hM_slope_nn P.hCred2 P.hC₂_floor
  have hC₂_ge1 : 1 ≤ C₂ := P.hC₂_floor.trans hC₂_ge_floor
  obtain ⟨C₁, hC₁, inputs⟩ := P.inputs C₂ hC₂_ge_floor
  have hKb_pos : 0 < 122900 * C₁ := by linarith
  obtain ⟨b_sub, hb_sub_pos, hb_sub_lt, hb_sub_ineq⟩ :=
    step4_b_sublinear d hKb_pos (show 0 < c_star / 5 by positivity)
  let b₀ : ℝ := min b_sub (P.b_lim / 2)
  have hb₀_pos : 0 < b₀ := lt_min hb_sub_pos (by have := P.hb_lim_pos; positivity)
  have hb₀_lt : b₀ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) hb_sub_lt
  refine ⟨b₀, c_star, hb₀_pos, hb₀_lt, hc_star_pos, ?_⟩
  intro b hb_pos hb_le_b₀
  have hb_lt8 : b < 1 / 8 := lt_of_le_of_lt hb_le_b₀ hb₀_lt
  have hb_le1 : b ≤ 1 := by linarith only [hb_lt8]
  have hb_le_lim : b ≤ P.b_lim :=
    (hb_le_b₀.trans (min_le_right _ _)).trans (by linarith [P.hb_lim_pos])
  have hd_exp : (d.toReal - 1) / d.toReal = (1 : ℝ) / 2 := by norm_num [d, Dim.toReal]
  have hb_rpow_pos : 0 < b ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hb_pos _
  have hsurf_b_fifth : 61450 * (2 * C₁ * b) ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) := by
    have h1 := hb_sub_ineq hb_pos (hb_le_b₀.trans (min_le_left _ _))
    rw [hd_exp] at h1; linarith only [h1]
  -- Choose `w ≥ C₁` so `61450 * (2 C₁ / w) ≤ (c_star / 5) b^{1/2}`
  let w : ℝ := max C₁ ((5 * 122900 * C₁) / (c_star * b ^ ((1 : ℝ) / 2)))
  have hw_ge_C1 : C₁ ≤ w := le_max_left _ _
  have hw_ge1 : 1 ≤ w := hC₁.trans hw_ge_C1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hsurf_w_fifth : 61450 * (2 * C₁ * (1 / w)) ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) := by
    have hw_hi : (5 * 122900 * C₁) / (c_star * b ^ ((1 : ℝ) / 2)) ≤ w := le_max_right _ _
    have h1 : 61450 * (2 * C₁ * (1 / w)) = (122900 * C₁) / w := by ring
    rw [h1, div_le_iff₀ hw_pos]
    have hm := mul_le_mul_of_nonneg_left hw_hi
      (show 0 ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) by positivity)
    have hid : ((c_star / 5) * b ^ ((1 : ℝ) / 2)) *
        ((5 * 122900 * C₁) / (c_star * b ^ ((1 : ℝ) / 2))) = 122900 * C₁ := by
      field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
    linarith only [hm, hid]
  -- Choose `η = η₀`
  obtain ⟨ρ, η₀, hρ_pos, hρ_half, hη₀_pos, hη_fn⟩ := inputs b hb_pos hb_le_lim w hw_ge_C1
  obtain ⟨Cw, c_cell, s_base, hCw_lo, hc_cell_pos, hs_base1, hM_fn⟩ :=
    hη_fn η₀ hη₀_pos le_rfl
  have hCw_pos : 0 < Cw := lt_of_lt_of_le (by positivity) hCw_lo
  have hC_β := P.hC_β
  let cw_base : ℝ := min ((P.c_T * c_cell) / (4 * (P.C_β + 1))) (((c_hot / 2) * C₂) / 968)
  let cw_eff : ℝ := min cw_base P.c_D
  have hcw_base_pos : 0 < cw_base := lt_min (by positivity) (by positivity)
  have hcw_eff_pos : 0 < cw_eff := lt_min hcw_base_pos hc_D
  -- Choose `M ≥ 20` for outer tail
  have htail_eps_pos : 0 < (c_star * b ^ ((1 : ℝ) / 2)) / (147456 * (2 : ℝ) ^ 19 * Cw) := by
    positivity
  obtain ⟨M, hM20, hM_decay⟩ := exists_radius_cutoff d htail_eps_pos
  have htail_abs :
      147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ 2 * (1 / 2 : ℝ) ^ M ≤
        c_star * b ^ ((1 : ℝ) / 2) := by
    have hm := mul_le_mul_of_nonneg_left hM_decay
      (show 0 ≤ 147456 * (2 : ℝ) ^ 19 * Cw by positivity)
    have hM2 : ((2 : ℝ) * M + 1) ^ d.toNat = ((2 : ℝ) * M + 1) ^ 2 := rfl
    rw [hM2] at hm
    have hid : (147456 * (2 : ℝ) ^ 19 * Cw) *
        ((c_star * b ^ ((1 : ℝ) / 2)) / (147456 * (2 : ℝ) ^ 19 * Cw)) =
        c_star * b ^ ((1 : ℝ) / 2) := by field_simp [hCw_pos.ne']
    linarith [hm, hid]
  -- Choose `s₀` AFTER `M`, also absorbing `C_red3 * M² / s₁ ≤ (c_star / 5) b^{1/2}`!
  have hCred2 := P.hCred2
  have hCred3 := P.hCred3
  let s₀ : ℝ := max (max s_base Cw)
    (max ((147456 * Cw) / cw_eff)
      (max ((16 * c_star * 11 * C_hz) / (c_hot / 2))
        (max ((5 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((1 : ℝ) / 2)))
          ((5 * P.C_red3 * (M : ℝ) ^ 2) / (c_star * b ^ ((1 : ℝ) / 2))))))
  have hs₀_ge_base : max s_base Cw ≤ s₀ := le_max_left _ _
  have hs₀_ge1 : 1 ≤ s₀ := (hs_base1.trans (le_max_left _ _)).trans hs₀_ge_base
  refine ⟨M, s₀, ρ, by omega, hs₀_ge1, hρ_pos, hρ_half, ?_⟩
  intro S hs₀S
  have hS_ge1 : 1 ≤ S := hs₀_ge1.trans hs₀S
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hCred1 := P.hCred1
  have hρ_const := Sec1.rhoStarConst_pos d
  let V_act_S : ℝ := 4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * S ^ 2
  have hV_act_pos : 0 < V_act_S := by dsimp only [V_act_S]; positivity
  let t_min_S : ℝ := min (b / 72) (1 / (64 * rhoStarConst d * S ^ 2))
  have ht_min_pos : 0 < t_min_S := lt_min (by positivity) (by positivity)
  let C_t_S : ℝ := 4 * c_star * b ^ ((1 : ℝ) / 2) * S * (1 + 3 / t_min_S) * 11
  have hCt_S_pos : 0 < C_t_S := by dsimp only [C_t_S]; positivity
  let target_pay : ℝ := c_star * b ^ ((1 : ℝ) / 2)
  have htarget_pos : 0 < target_pay := by dsimp only [target_pay]; positivity
  let δ_red : ℝ := min (1 / 2) ((target_pay / 3) / ((P.C_red1 + 1) * S ^ 2 * V_act_S))
  have hδ_red_pos : 0 < δ_red := lt_min (by norm_num) (by positivity)
  have hδ_red_half : δ_red ≤ 1 / 2 := min_le_left _ _
  let δ_out : ℝ := (target_pay / 3) / (C_t_S * V_act_S)
  have hδ_out_pos : 0 < δ_out := by dsimp only [δ_out]; positivity
  let δ_β : ℝ := (target_pay / 3) / (cw_base * ((2 : ℝ) * M + 1) ^ 2)
  have hδ_β_pos : 0 < δ_β := by dsimp only [δ_β]; positivity
  obtain ⟨ε_in, R₀_in, hε_in, hR₀_in1, hR_fn⟩ :=
    hM_fn M hM20 S (hs₀_ge_base.trans hs₀S) δ_red δ_out δ_β
      hδ_red_pos hδ_red_half hδ_out_pos hδ_β_pos
  obtain ⟨ε_slope,R_slope,hε_slope,_hR_slope1,hslope_bound⟩ :=
    Marginal.shifted_scale d (by positivity : 0 < 8*b) (by linarith) hc one_pos one_pos
  have hA := P.hA
  let R₀ : ℝ := max (max R₀_in (max R_hot R_slope))
    ((5 * 61450 * 2 * P.A + 1) / (c_star * b ^ ((1 : ℝ) / 2)))
  have hR₀_ge1 : 1 ≤ R₀ := (hR₀_in1.trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨min ε_in ε_slope,R₀,lt_min hε_in hε_slope,hR₀_ge1,?_⟩
  intro J hJ hR₀_le q hq hperiod hs₁_Icc Z hZ e hel hconv m hm_supp
  set R := polaronR .d2 (4 / J)
  set s₁ := width .d2 J q
  have hR_ge_in : R₀_in ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR₀_le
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
  have hs₁_Icc_base : s₁ ∈ Set.Icc (max s_base Cw) S := ⟨hs₀_ge_base.trans hs₁_lo, hs₁_hi⟩
  have hs₁_Cw : Cw ≤ s₁ := (le_max_right _ _).trans hs₁_Icc_base.1
  have hq_eq : (q : ℝ) = s₁ * R := by
    dsimp only [s₁, width, R]; exact (div_mul_cancel₀ _ hR_pos.ne').symm
  have h21 : 21 * w * R ≤ (q : ℝ) := by
    rw [hq_eq]
    exact mul_le_mul_of_nonneg_right ((show 21 * w ≤ 1000 * w by linarith).trans (hCw_lo.trans hs₁_Cw))
      hR_pos.le
  have hRq : 4 * R ≤ (q : ℝ) := (by nlinarith : 4 * R ≤ 21 * w * R).trans h21
  have hsl := hslope_bound hJ (min_le_right ε_in ε_slope) hR_ge_slope Z hZ e hel m hm_supp
  have hm_res_le : R ^ 2 * m ≤ kappaConst d + 1 :=
    (sub_le_iff_le_add'.mp (abs_le.mp hsl.2.1).2)
  have hp : 0 ≤ pressure e (cutoff .d2 J (8*b)) m := by
    have h := mul_nonneg hsl.2.2.2.2.1.1 hJ.le
    rwa [div_mul_cancel₀ _ hJ.ne'] at h
  -- Verify all 5 deterministic absorption inequalities
  have hs₁_hot : 16 * c_star * 11 * C_hz ≤ (c_hot / 2) * s₁ := by
    have h1 : (16 * c_star * 11 * C_hz) / (c_hot / 2) ≤ s₁ :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs₁_lo
    linarith [(div_le_iff₀ (half_pos hc_hot_pos)).mp h1]
  have hcharge_abs : 147456 * Cw ≤ cw_eff * s₁ := by
    have h1 : (147456 * Cw) / cw_eff ≤ s₁ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs₁_lo
    linarith [(div_le_iff₀ hcw_eff_pos).mp h1]
  have hsurf_s1_fifth : 61450 * (4 * P.C_red2 / s₁) ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) := by
    have h1 : (5 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((1 : ℝ) / 2)) ≤ s₁ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hs₁_lo
    have hrew : 61450 * (4 * P.C_red2 / s₁) = (61450 * 4 * P.C_red2) / s₁ := by ring
    rw [hrew, div_le_iff₀ hs₁_pos]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) by positivity)
    have hid : ((c_star / 5) * b ^ ((1 : ℝ) / 2)) *
        ((5 * 61450 * 4 * P.C_red2) / (c_star * b ^ ((1 : ℝ) / 2))) = 61450 * 4 * P.C_red2 := by
      field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
    linarith only [hm, hid]
  have hsurf_M_fifth : P.C_red3 * (M : ℝ) ^ 2 / s₁ ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) := by
    have h1 : (5 * P.C_red3 * (M : ℝ) ^ 2) / (c_star * b ^ ((1 : ℝ) / 2)) ≤ s₁ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hs₁_lo
    rw [div_le_iff₀ hs₁_pos]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) by positivity)
    have hid : ((c_star / 5) * b ^ ((1 : ℝ) / 2)) *
        ((5 * P.C_red3 * (M : ℝ) ^ 2) / (c_star * b ^ ((1 : ℝ) / 2))) = P.C_red3 * (M : ℝ) ^ 2 := by
      field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
    linarith only [hm, hid]
  have hsurf_R_fifth : 61450 * (2 * P.A / R) ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) := by
    have h1 : (5 * 61450 * 2 * P.A + 1) / (c_star * b ^ ((1 : ℝ) / 2)) ≤ R :=
      (le_max_right _ _).trans hR₀_le
    have hrew : 61450 * (2 * P.A / R) = (61450 * 2 * P.A) / R := by ring
    rw [hrew, div_le_iff₀ hR_pos]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (c_star / 5) * b ^ ((1 : ℝ) / 2) by positivity)
    have hid : ((c_star / 5) * b ^ ((1 : ℝ) / 2)) *
        ((5 * 61450 * 2 * P.A + 1) / (c_star * b ^ ((1 : ℝ) / 2))) = 61450 * 2 * P.A + 1 / 5 := by
      field_simp [hc_star_pos.ne', hb_rpow_pos.ne']
    linarith only [hm, hid]
  have hsurf_abs :
      61450 * (2 * C₁ * (1 / w + b) + 4 * P.C_red2 / s₁ + 2 * P.A / R) +
        P.C_red3 * (M : ℝ) ^ 2 / s₁ ≤ c_star * b ^ ((1 : ℝ) / 2) := by
    linarith [hsurf_w_fifth, hsurf_b_fifth, hsurf_s1_fifth, hsurf_M_fifth, hsurf_R_fifth]
  have hdelta_abs :
      let t_thresh := min (b / 72) (1 / (64 * rhoStarConst .d2 * s₁ ^ 2))
      let C_t := 4 * c_star * b ^ ((1 : ℝ) / 2) * s₁ * (1 + 3 / t_thresh) * 11
      let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) * δ_out +
        cw_base * ((2 : ℝ) * M + 1) ^ 2 * δ_β
      (P.C_red1 * δ_red * s₁ ^ 2 * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) + C_err) ≤
        c_star * b ^ ((1 : ℝ) / 2) * s₁ := by
    intro t_thresh C_t C_err
    have hs_pow_le : s₁ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs₁_pos.le hs₁_hi 2
    have hV_le : 4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2 ≤ V_act_S := by
      dsimp only [V_act_S]; linarith only [hs_pow_le]
    have ht_ge : t_min_S ≤ t_thresh :=
      min_le_min le_rfl (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hs_pow_le (by positivity)))
    have hCt_le : C_t ≤ C_t_S := by
      dsimp only [C_t, C_t_S]
      have hdiv : 1 + 3 / t_thresh ≤ 1 + 3 / t_min_S :=
        add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) ht_min_pos ht_ge)
      have hm1 := mul_le_mul hs₁_hi hdiv (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1
        (show 0 ≤ 4 * c_star * b ^ ((1 : ℝ) / 2) by positivity)
      linarith [mul_le_mul_of_nonneg_right hm2 (by norm_num : (0 : ℝ) ≤ 11)]
    have hd1 : P.C_red1 * δ_red * s₁ ^ 2 * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) ≤
        target_pay / 3 := by
      have hδr : δ_red ≤ (target_pay / 3) / ((P.C_red1 + 1) * S ^ 2 * V_act_S) := min_le_right _ _
      have hprod1 : P.C_red1 * s₁ ^ 2 ≤ (P.C_red1 + 1) * S ^ 2 :=
        mul_le_mul (by linarith) hs_pow_le (by positivity) (by positivity)
      have hprod2 : (P.C_red1 * s₁ ^ 2) * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) ≤
          ((P.C_red1 + 1) * S ^ 2) * V_act_S :=
        mul_le_mul hprod1 hV_le (by positivity) (by positivity)
      calc P.C_red1 * δ_red * s₁ ^ 2 * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2)
          = δ_red * ((P.C_red1 * s₁ ^ 2) * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2)) := by ring
        _ ≤ ((target_pay / 3) / ((P.C_red1 + 1) * S ^ 2 * V_act_S)) *
              (((P.C_red1 + 1) * S ^ 2) * V_act_S) :=
            mul_le_mul hδr hprod2 (by positivity) (by positivity)
        _ = target_pay / 3 := by
            have h1 : P.C_red1 + 1 ≠ 0 := by positivity
            have h2 : S ^ 2 ≠ 0 := by positivity
            field_simp [h1, h2, hV_act_pos.ne']
    have hd2 : C_t * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) * δ_out ≤ target_pay / 3 := by
      have hprod := mul_le_mul hCt_le hV_le (by positivity) hCt_S_pos.le
      calc C_t * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) * δ_out
          ≤ (C_t_S * V_act_S) * δ_out := mul_le_mul_of_nonneg_right hprod hδ_out_pos.le
        _ = target_pay / 3 := by dsimp only [δ_out]; field_simp [hCt_S_pos.ne', hV_act_pos.ne']
    have hd3 : cw_base * ((2 : ℝ) * M + 1) ^ 2 * δ_β = target_pay / 3 := by
      dsimp only [δ_β]
      have hMne : ((2 : ℝ) * M + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hcw_base_pos.ne', hMne]
    have hsum : P.C_red1 * δ_red * s₁ ^ 2 * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) + C_err ≤
        target_pay := by dsimp only [C_err]; linarith only [hd1, hd2, hd3]
    calc _ ≤ target_pay * 1 := by linarith
      _ ≤ target_pay * s₁ := mul_le_mul_of_nonneg_left hs₁_ge1 htarget_pos.le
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
  obtain ⟨n_σ,W,μ,K,T,β,D_pos,π_σ,p_raw,p_trunc,π_I,p_rep,G,H,
    ε_star,ξ_glue,ξ_red,ξ_one,ξ_T,hD_nn,hε_star,hξ_one,hξ_T,hξ_sum,hT,hσ,hcol⟩ :=
    hL_sec45 hEven D h hh u ψ v hψ h1 hv hg_adm
  have hhot_g : ∀ r : Radii M,
      (∀ S_ψ : Finset (Sites .d2 L), S_ψ ⊆ hotZone .d2 L q M R C₂ u g r.1 →
        let Ur := hotCore .d2 L q M R C₂ u g r.1
        c_hot * ∑ Q ∈ hotCubesAt .d2 L q M R C₂ u g r.1, fiveEnergy .d2 R q g Q ≤
          weightedKinetic .d2 R (psiTildeHot q Ur) g -
            (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) g -
            P.C_red2 * cubeWeight D J g S_ψ) ∧
      (cubeWeight D J g (hotZone .d2 L q M R C₂ u g r.1) ≤
        C_hz * (width .d2 J q ^ 2)⁻¹ *
          ∑ Q ∈ hotCubesAt .d2 L q M R C₂ u g r.1, fiveEnergy .d2 R q g Q) := by
    intro r
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    have hc_eq : (1 / (2 * (5 : ℝ) ^ Dim.d2.toNat)) = c_hot := by
      norm_num [c_hot, Dim.toNat]
    refine ⟨fun S_ψ hS => ?_, ?_⟩
    · have ha := (hhot_thm hL3 hr_lo (by omega : r.1 + 10 ≤ M) D hJ hb_le1 hm_res_le
        hR_ge_hot hs₁_ge1 hg_adm (S_ψ := S_ψ) hS).1
      rw [hc_eq] at ha
      simpa [d, R, Dim.toNat] using ha
    · have hb := (hhot_thm hL3 hr_lo (by omega : r.1 + 10 ≤ M) D hJ hb_le1 hm_res_le
        hR_ge_hot hs₁_ge1 hg_adm (S_ψ := hotZone .d2 L q M R C₂ u g r.1) (Finset.Subset.refl _)).2
      simpa [d, R, Dim.toNat] using hb
  have hres := absorb2D_deterministic_rescaled D W K hM20 hJ rfl hR1 hw_ge1 hRq h21 P.hA
    hb_pos hb_le1 hp (by linarith [hC₁]) hC₂_ge1 hCw_pos.le
    P.hC_β hC_hz_pos P.hCred1 P.hCred2 P.hCred3 P.hc_T P.hc_pay hc_cell_pos hc_hot_pos P.hc_D
    hδ_red_pos.le hδ_red_half hδ_out_pos.le hδ_β_pos.le hε_star hξ_one hξ_T
    hg_adm hg_nsq hT hD_nn hσ hcol hhot_g hs₁_hot hsurf_abs hcharge_abs htail_abs hdelta_abs

  have hcancel : R^2 * (2*gain d J b c_star q) = c_star * b ^ ((1:ℝ)/2) * s₁ := by
    change R^2 * (2 * (_ / (2*R^2))) = _
    unfold s₁
    rw [hd_exp,show d.toNat - 1 = 1 from rfl,pow_one]
    field_simp
    rfl
  rw [hcancel,← payment_gauged D J u hv hψ.1]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hξ_sum
    (show 0 ≤ vol d R (Finset.univ : Region d L) by unfold vol; positivity)) _).trans hres

end WeakExchange.Absorb.ZCase
