-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Complex version of the two-size exterior reduction in SquareTJ.ReductionLaw2D.
module

public import SquareTJ.ReductionStep1_2D
public import SquareTJ.OutsideCut2D
public import SquareTJ.PartitionKinetic2D
public import SquareTJ.Reduction2D
public import WeakExchange.ExteriorShape
public import WeakExchange.ExteriorSupport
public import WeakExchange.ExteriorSlope
public import WeakExchange.ExteriorLengths
public import WeakExchange.ExteriorCost
public import FixedU.PlanarFinite
public import FixedU.PositiveGain
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Leaf2D SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open SquareTJ.ReductionStep1_2D SquareTJ.OutsideCut2D SquareTJ.PartitionQbar2D
open SquareTJ.PartitionKinetic2D SquareTJ.CubeColoring2D SquareTJ.Reduction2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

def ReductionEstimate (α c₀ : ℝ) : Prop :=
  ∃ C_red1 C_red2 C_red3 c_D : ℝ,
    0 ≤ C_red1 ∧ 0 ≤ C_red2 ∧ 0 ≤ C_red3 ∧ 0 < c_D ∧
    ∀ (C₂ : ℝ), 1 ≤ C₂ →
    ∀ (b : ℝ), 0 < b → b < 1 / 8 →
    ∀ (w : ℝ), 1 ≤ w →
    ∀ (η : ℝ), 0 < η →
    ∀ (M : ℕ), 20 ≤ M →
    ∀ (S : ℝ), 1000 * w ≤ S →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∃ (n_red : ℕ) (τ_red : ℝ),
      1 ≤ n_red ∧ 1 ≤ δ ^ 3 * (n_red : ℝ) ∧ 0 < τ_red ∧ τ_red ≤ δ ∧
    ∀ (n : ℕ), n_red ≤ n →
    ∀ (τ : ℝ), 0 < τ → τ ≤ τ_red →
    ∀ (s₀ : ℝ → ℕ), Eq31Scales (1 / 10) n s₀ →
    ∀ᶠ R : ℝ in atTop,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ {J m : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
        |R ^ 2 * m - kappaConst .d2| ≤ δ / 200 →
      ∀ (q : ℕ) (hq : 2 ≤ q), (q : ℝ) / R ∈ Set.Icc (1000 * w) S →
        NoReadGeometry2D R w q l l₁ →
      ∀ (W : Window), W.n = n → W.s = s₀ R → W.α = α → W.δ = 1 / 16 →
      ∀ (ξ : ℝ), 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (u : Sites .d2 L → Kind) (g : CWave .d2 L),
        D.complexAllowed J b M u g → nsq g = 1 →
      ∀ (X : NoReadSample2DC p p₁ l l₁ (Outside.nonVoidZone .d2 L q u) g),
        let μ := Balanced.balancedMu .d2 R n (s₀ R);
        X.Cubes D K τ η →
        ExactCosts X W q R μ δ τ →
        ∀ r : ℕ, 10 ≤ r → r + 10 ≤ M →
          let O_r := Absorb.outerRegion .d2 L q u r;
          let π_I := Exterior.law hq p l O_r;
          let Ur := Absorb.ZCase.hotCore .d2 L q M R C₂ u g r;
          let ψ_r := Absorb.psiHot q Ur;
          let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => Absorb.psiHot_mem_Icc q Ur x;
          let s₁ := (q : ℝ) / R;
          ∃ (S_φ S_ψ : Finset (Sites .d2 L)),
            S_φ ⊆ Absorb.collarBoundary .d2 q O_r ∧
            S_ψ ⊆ Absorb.ZCase.hotZone .d2 L q M R C₂ u g r ∧
            π_I.mean (fun I => X.ν.mean (fun σ =>
                (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
                (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ)) +
              Absorb.ZCase.weightedKinetic .d2 R (Absorb.psiTildeHot q Ur) g -
              (R ^ 2 * m) * Absorb.ZCase.weightedOccupation (Absorb.psiTildeHot q Ur) g +
              c_D * ∑ Q ∈ eligibleCubes L q M R C₂ u g r, D_pos_physC p₁ l₁ q W R g Q -
              C_red1 * δ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) -
              C_red2 * Absorb.ZCase.cubeWeight D J g S_φ -
              C_red2 * Absorb.ZCase.cubeWeight D J g S_ψ -
              C_red3 * (M : ℝ) ^ 2 * D.complexPayment J u g -
              ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
            π_I.mean (fun I => Flex.activeExterior .d2 R (R ^ 2 * m) Iᶜ (Outside.nonVoidZone .d2 L q u) g)
section AsymptoticReduction2D

private lemma alphaMax2D_lt_alpha2 : alphaMax2D < 1 / (Real.pi - 1) := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  rw [lt_div_iff₀ (by linarith)]
  unfold alphaMax2D HubbardPlane.alpha2
  linarith

private lemma eventually_rpow_bounds_smallCell :
    ∀ᶠ R : ℝ in atTop,
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (smallCellSide2D R : ℝ) ∧
      (smallCellSide2D R : ℝ) ≤ R ^ (1 - (1 : ℝ) / 10) := by
  have hR_large : ∀ᶠ R : ℝ in atTop, (2 : ℝ) ≤ R ^ ((9 : ℝ) / 20) ∧
      (2 : ℝ) ≤ R ^ ((9 : ℝ) / 20) := by
    have ht : Tendsto (fun R : ℝ => R ^ ((9 : ℝ) / 20)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [ht.eventually_ge_atTop 2] with R hR
    exact ⟨hR, hR⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hR_large] with R hR1 ⟨h2, _⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  rw [smallCellSide2D_eq_ceil_rpow hR0]
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans (Nat.le_ceil _)
  · have hceil : (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) ≤ R ^ ((9 : ℝ) / 20) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hR0 _)).le
    have h2le : R ^ ((9 : ℝ) / 20) + 1 ≤ 2 * R ^ ((9 : ℝ) / 20) := by linarith
    have hmul : 2 * R ^ ((9 : ℝ) / 20) ≤ R ^ ((9 : ℝ) / 20) * R ^ ((9 : ℝ) / 20) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR0 _)
    rw [← Real.rpow_add (zero_lt_one.trans_le hR1)] at hmul
    exact hceil.trans (h2le.trans (hmul.trans (by
      have : (9 : ℝ) / 20 + 9 / 20 = 1 - 1 / 10 := by norm_num
      rw [this])))

private lemma eventually_rpow_bounds_largeCell {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    ∀ᶠ R : ℝ in atTop,
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (largeCellSide2D R c₀ w : ℝ) ∧
      (largeCellSide2D R c₀ w : ℝ) ≤ R ^ (1 - (1 : ℝ) / 10) := by
  have ht1 : Tendsto (fun R : ℝ => R ^ ((1 : ℝ) / 15)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have ht2 : Tendsto (fun R : ℝ => R ^ ((2 : ℝ) / 5)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  let K : ℝ := 20 * (Real.sqrt (w / c₀) + 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ht1.eventually_ge_atTop (1 / (20 * Real.sqrt (w / c₀))),
    ht2.eventually_ge_atTop K] with R hR1 hlo hhi
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hsqrt_eq : Real.sqrt (w * R / c₀) = Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) := by
    rw [show w * R / c₀ = (w / c₀) * R by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow R]
  have hwc_pos : 0 < Real.sqrt (w / c₀) := Real.sqrt_pos.mpr (by positivity)
  unfold largeCellSide2D
  push_cast
  constructor
  · have h1 : 20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) ≤
        20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) := by
      rw [mul_assoc, ← hsqrt_eq]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
    have h2 : 1 ≤ 20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 15) := by
      have hm := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 20 * Real.sqrt (w / c₀))
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have h3 : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤
        (20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 15)) * R ^ ((1 : ℝ) / 3 + 1 / 10) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hR0.le _) h2
    have h4 : R ^ ((1 : ℝ) / 15) * R ^ ((1 : ℝ) / 3 + 1 / 10) = R ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hR0]; congr 1; norm_num
    linarith [h1, h3, show (20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 15)) * R ^ ((1 : ℝ) / 3 + 1 / 10) =
      20 * Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) by rw [mul_assoc, h4]]
  · have hceil : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ Real.sqrt (w * R / c₀) + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have h1 : 1 ≤ R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hR1 (by norm_num)
    have h2 : 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ K * R ^ ((1 : ℝ) / 2) := by
      dsimp only [K]
      nlinarith [hceil, hsqrt_eq, h1, hwc_pos]
    have h3 : K * R ^ ((1 : ℝ) / 2) ≤ R ^ ((2 : ℝ) / 5) * R ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hR0.le _)
    rw [← Real.rpow_add hR0] at h3
    exact h2.trans (h3.trans (by
      have : (2 : ℝ) / 5 + 1 / 2 = 1 - 1 / 10 := by norm_num
      rw [this]))

private lemma tendsto_inv_smallCell :
    Tendsto (fun R : ℝ => 1 / (smallCellSide2D R : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => R ^ ((9 : ℝ) / 20)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h1 : Tendsto (fun R : ℝ => (smallCellSide2D R : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [smallCellSide2D_eq_ceil_rpow hR]
    exact Nat.le_ceil _
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1

private lemma tendsto_inv_largeCell {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    Tendsto (fun R : ℝ => 1 / (largeCellSide2D R c₀ w : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => Real.sqrt (w * R / c₀)) atTop atTop := by
    have hlin : Tendsto (fun R : ℝ => (w / c₀) * R) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have heq : (fun R : ℝ => Real.sqrt (w * R / c₀)) = fun R => Real.sqrt ((w / c₀) * R) :=
      funext fun R => by congr 1; ring
    rw [heq]
    exact Filter.tendsto_atTop.mpr fun B => by
      filter_upwards [hlin.eventually_ge_atTop ((max B 0) ^ 2)] with R hR
      have h1 : max B 0 ≤ Real.sqrt ((w / c₀) * R) :=
        Real.le_sqrt_of_sq_le hR
      exact (le_max_left B 0).trans h1
  have h1 : Tendsto (fun R : ℝ => (largeCellSide2D R c₀ w : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    unfold largeCellSide2D; push_cast
    have hc : Real.sqrt (w * R / c₀) ≤ (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) := Nat.le_ceil _
    linarith [Real.sqrt_nonneg (w * R / c₀)]
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1

private lemma tendsto_smallCell_div_R :
    Tendsto (fun R : ℝ => (smallCellSide2D R : ℝ) / R) atTop (𝓝 0) := by
  have h0 : Tendsto (fun R : ℝ => 2 * R ^ (-((11 : ℝ) / 20))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 20)).const_mul 2
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    rw [smallCellSide2D_eq_ceil_rpow hR0.le]
    have hc : (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) ≤ 2 * R ^ ((9 : ℝ) / 20) := by
      have h1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hR0.le ((9 : ℝ) / 20))).le
      have h2 : 1 ≤ R ^ ((9 : ℝ) / 20) := Real.one_le_rpow hR1 (by norm_num)
      linarith
    have hdiv : R ^ ((9 : ℝ) / 20) / R = R ^ (-((11 : ℝ) / 20)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one R]
      rw [← Real.rpow_sub hR0]; congr 1; norm_num
    calc (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) / R
        ≤ (2 * R ^ ((9 : ℝ) / 20)) / R := div_le_div_of_nonneg_right hc hR0.le
      _ = 2 * R ^ (-((11 : ℝ) / 20)) := by rw [mul_div_assoc, hdiv]

private lemma tendsto_largeCell_div_R {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    Tendsto (fun R : ℝ => (largeCellSide2D R c₀ w : ℝ) / R) atTop (𝓝 0) := by
  let K : ℝ := 20 * (Real.sqrt (w / c₀) + 1)
  have h0 : Tendsto (fun R : ℝ => K * R ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    unfold largeCellSide2D; push_cast
    have hsqrt_eq : Real.sqrt (w * R / c₀) = Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) := by
      rw [show w * R / c₀ = (w / c₀) * R by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow R]
    have hc : 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ K * R ^ ((1 : ℝ) / 2) := by
      have h1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (w * R / c₀))).le
      have h2 : 1 ≤ R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hR1 (by norm_num)
      dsimp only [K]; nlinarith [h1, hsqrt_eq, h2, Real.sqrt_nonneg (w / c₀)]
    have hdiv : R ^ ((1 : ℝ) / 2) / R = R ^ (-((1 : ℝ) / 2)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one R]
      rw [← Real.rpow_sub hR0]; congr 1; norm_num
    calc 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) / R
        ≤ (K * R ^ ((1 : ℝ) / 2)) / R := div_le_div_of_nonneg_right hc hR0.le
      _ = K * R ^ (-((1 : ℝ) / 2)) := by rw [mul_div_assoc, hdiv]

private lemma tendsto_cell_div_slow_sq {n : ℕ} {s₀ : ℝ → ℕ}
    (hslow : Balanced.SlowScale n s₀) {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw : 0 < w) :
    Tendsto (fun R : ℝ => ((smallCellSide2D R : ℝ) / (s₀ R : ℝ)) ^ 2 +
      ((largeCellSide2D R c₀ w : ℝ) / (s₀ R : ℝ)) ^ 2) atTop (𝓝 0) := by
  let K : ℝ := 20 * (Real.sqrt (w / c₀) + 1)
  have h0 : Tendsto (fun R : ℝ => (4 + K ^ 2) * R ^ (-((9 : ℝ) / 10))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).const_mul (4 + K ^ 2)
  refine squeeze_zero' ?_ ?_ h0
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ), Exterior.slow_window hslow] with R hR1 ⟨hs_lo, _⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have hroot : Exterior.root R ^ 19 = R ^ ((19 : ℝ) / 20) := by
      unfold Exterior.root
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; norm_num
    rw [hroot] at hs_lo
    have hs_pos : 0 < (s₀ R : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hR0 _) hs_lo
    have hsm : ((smallCellSide2D R : ℝ) / (s₀ R : ℝ)) ^ 2 ≤ 4 * R ^ (-((9 : ℝ) / 10)) := by
      rw [smallCellSide2D_eq_ceil_rpow hR0.le]
      have hc : (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) ≤ 2 * R ^ ((9 : ℝ) / 20) := by
        have h1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hR0.le ((9 : ℝ) / 20))).le
        have h2 : 1 ≤ R ^ ((9 : ℝ) / 20) := Real.one_le_rpow hR1 (by norm_num)
        linarith
      have hq : (⌈R ^ ((9 : ℝ) / 20)⌉₊ : ℝ) / (s₀ R : ℝ) ≤
          (2 * R ^ ((9 : ℝ) / 20)) / R ^ ((19 : ℝ) / 20) :=
        div_le_div₀ (by positivity) hc (Real.rpow_pos_of_pos hR0 _) hs_lo
      have hsq := pow_le_pow_left₀ (by positivity) hq 2
      refine hsq.trans ?_
      rw [mul_div_assoc, mul_pow, ← Real.rpow_sub hR0, ← Real.rpow_mul_natCast hR0.le]
      have hle : R ^ (((9 : ℝ) / 20 - 19 / 20) * (2 : ℕ)) ≤ R ^ (-((9 : ℝ) / 10)) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hlg : ((largeCellSide2D R c₀ w : ℝ) / (s₀ R : ℝ)) ^ 2 ≤ K ^ 2 * R ^ (-((9 : ℝ) / 10)) := by
      unfold largeCellSide2D; push_cast
      have hsqrt_eq : Real.sqrt (w * R / c₀) = Real.sqrt (w / c₀) * R ^ ((1 : ℝ) / 2) := by
        rw [show w * R / c₀ = (w / c₀) * R by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow R]
      have hc : 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ K * R ^ ((1 : ℝ) / 2) := by
        have h1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (w * R / c₀))).le
        have h2 : 1 ≤ R ^ ((1 : ℝ) / 2) := Real.one_le_rpow hR1 (by norm_num)
        dsimp only [K]; nlinarith [h1, hsqrt_eq, h2, Real.sqrt_nonneg (w / c₀)]
      have hq : 20 * (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) / (s₀ R : ℝ) ≤
          (K * R ^ ((1 : ℝ) / 2)) / R ^ ((19 : ℝ) / 20) :=
        div_le_div₀ (by positivity) hc (Real.rpow_pos_of_pos hR0 _) hs_lo
      have hsq := pow_le_pow_left₀ (by positivity) hq 2
      refine hsq.trans (le_of_eq ?_)
      rw [mul_div_assoc, mul_pow, ← Real.rpow_sub hR0, ← Real.rpow_mul_natCast hR0.le]
      congr 2; norm_num
    linarith

set_option maxHeartbeats 1200000 in
/-- **Main Theorem (`SquareTJ.ReductionLaw2D`)**:
discharges `Statements2D.ReductionEstimate α c₀` completely from
`Statements2D.PositiveGain α` (for `0 < c₀ ≤ 1 / 100` and `alphaMin2D ≤ α < alphaMax2D`). -/
theorem reduction2DEstimate2D_of_theorem_3_1 {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : PositiveGain α) :
    ReductionEstimate α c₀ := by
  have hα_le1 : α ≤ 1 := by
    have : α < 0.875 / 1.875 := by simpa [alphaMax2D, HubbardPlane.alpha2] using hα_lt
    linarith
  obtain ⟨κGain, C31, hGain, hC31, h31_all⟩ := h31
  refine ⟨C_red1_2D, C_red2_2D, C_red3_2D, c_D_2D,
    by dsimp only [C_red1_2D]; have := step1ExConst2D_pos; have := Sec1.rhoStarConst_pos .d2; have := Sec1.kappaConst_pos .d2; nlinarith,
    by dsimp only [C_red2_2D]; have := step1ExConst2D_pos; have := Sec1.rhoStarConst_pos .d2; nlinarith,
    by dsimp only [C_red3_2D]; have := Sec1.rhoStarConst_pos .d2; nlinarith,
    by norm_num [c_D_2D], ?_⟩
  intro C₂ _hC₂ b _hb hb8 w hw η _hη M hM S _hS δ hδ0 hδ_half
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  let δ' : ℝ := δ / 100
  have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
  let δ₃₁ : ℝ := min (δ' / max C31 1) (1 / 4)
  have hδ₃₁_pos : 0 < δ₃₁ := lt_min (div_pos hδ'0 (lt_max_of_lt_left hC31)) (by norm_num)
  have hδ₃₁_le : δ₃₁ ≤ 1 / 4 := min_le_right _ _
  have hC31_δ : C31 * δ₃₁ ≤ δ' := by
    have h1 : δ₃₁ ≤ δ' / max C31 1 := min_le_left _ _
    have hmax_pos : 0 < max C31 1 := lt_max_of_lt_left hC31
    calc C31 * δ₃₁ ≤ max C31 1 * δ₃₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ₃₁_pos.le
      _ ≤ max C31 1 * (δ' / max C31 1) := mul_le_mul_of_nonneg_left h1 hmax_pos.le
      _ = δ' := mul_div_cancel₀ _ hmax_pos.ne'
  obtain ⟨b₀, _, h31_b⟩ := h31_all 1810 (by norm_num) δ₃₁ hδ₃₁_pos hδ₃₁_le
  have h31_ev := h31_b b₀ le_rfl
  let n_red : ℕ := max 1 (max ⌈1 / δ ^ 3⌉₊ ⌈1 / δ₃₁ ^ 3⌉₊)
  have hn1 : 1 ≤ n_red := le_max_left _ _
  have hn_δ : 1 ≤ δ ^ 3 * (n_red : ℝ) := by
    have h1 : 1 / δ ^ 3 ≤ (n_red : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    have := mul_le_mul_of_nonneg_left h1 (pow_pos hδ0 3).le
    rwa [mul_one_div_cancel (pow_pos hδ0 3).ne'] at this
  have hn_δ₃₁ : 1 ≤ δ₃₁ ^ 3 * (n_red : ℝ) := by
    have h1 : 1 / δ₃₁ ^ 3 ≤ (n_red : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    have := mul_le_mul_of_nonneg_left h1 (pow_pos hδ₃₁_pos 3).le
    rwa [mul_one_div_cancel (pow_pos hδ₃₁_pos 3).ne'] at this
  refine ⟨n_red, δ, hn1, hn_δ, hδ0, le_rfl, ?_⟩
  intro n hn τ hτ0 hτ_le s₀ hs₀
  have hn1' : 1 ≤ n := hn1.trans hn
  have hn_δ₃₁' : 1 ≤ δ₃₁ ^ 3 * (n : ℝ) :=
    hn_δ₃₁.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (pow_pos hδ₃₁_pos 3).le)
  have hs_ge1 : ∀ᶠ R : ℝ in atTop, 1 ≤ s₀ R := hs₀.grows.eventually_ge_atTop 1
  have hμ_lim : Tendsto (fun R => R ^ 2 * Balanced.balancedMu .d2 R n (s₀ R)) atTop (𝓝 (kappaConst .d2)) :=
    Balanced.tendsto_balancedMu_rescaled .d2 hn1' tendsto_id hs_ge1 hs₀.sublinear
  have hslope_ev : ∀ᶠ R : ℝ in atTop,
      |R ^ 2 * Balanced.balancedMu .d2 R n (s₀ R)| ≤ kappaConst .d2 + 1 ∧
      ∀ m : ℝ, |R ^ 2 * m - kappaConst .d2| ≤ δ / 200 →
        |R ^ 2 * m - R ^ 2 * Balanced.balancedMu .d2 R n (s₀ R)| ≤ δ / 100 := by
    filter_upwards [Metric.tendsto_nhds.mp hμ_lim (δ/200) (by positivity)] with R h
    rw [Real.dist_eq] at h
    have h₁ := abs_lt.mp h
    constructor
    · rw [abs_le]
      constructor <;> linarith only [h₁,hδ_half,Sec1.kappaConst_pos .d2]
    intro m hm
    rw [abs_le] at hm ⊢
    constructor <;> linarith only [h₁,hm]
  have hstop_small : ∀ᶠ R : ℝ in atTop,
      ((2 ^ n * s₀ R : ℕ) : ℝ) / R ≤ min 1 (1 / (728 ^ 3 / δ' ^ 2 + 728)) :=
    hs₀.sublinear.eventually (ge_mem_nhds (lt_min zero_lt_one (by positivity)))
  have hinv_small : ∀ᶠ R : ℝ in atTop,
      1 / (smallCellSide2D R : ℝ) + (smallCellSide2D R : ℝ) / R +
      1 / (largeCellSide2D R c₀ w : ℝ) + (largeCellSide2D R c₀ w : ℝ) / R ≤
      min δ (1 / (10 * max S 1)) := by
    have ht : Tendsto (fun R : ℝ =>
        1 / (smallCellSide2D R : ℝ) + (smallCellSide2D R : ℝ) / R +
        1 / (largeCellSide2D R c₀ w : ℝ) + (largeCellSide2D R c₀ w : ℝ) / R) atTop (𝓝 0) := by
      have := ((tendsto_inv_smallCell.add tendsto_smallCell_div_R).add
        (tendsto_inv_largeCell hc₀ hw0)).add (tendsto_largeCell_div_R hc₀ hw0)
      simpa using this
    exact ht.eventually (ge_mem_nhds (lt_min hδ0 (by positivity)))
  have htrunc_ev : ∀ᶠ R : ℝ in atTop,
      8 * (1 + 1 / δ') * (partLossConst / τ ^ 2) *
        (((smallCellSide2D R : ℝ) / (s₀ R : ℝ)) ^ 2 +
         ((largeCellSide2D R c₀ w : ℝ) / (s₀ R : ℝ)) ^ 2) ≤ δ' := by
    have ht := (tendsto_cell_div_slow_sq hs₀.slow hc₀ hw0).const_mul
      (8 * (1 + 1 / δ') * (partLossConst / τ ^ 2))
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds hδ'0)
  have hchem_ev : ∀ᶠ R : ℝ in atTop,
      (kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
        (((smallCellSide2D R : ℝ) / R) ^ 2 + ((largeCellSide2D R c₀ w : ℝ) / R) ^ 2) ≤ δ' := by
    have hsq1 : Tendsto (fun R : ℝ => ((smallCellSide2D R : ℝ) / R) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_smallCell_div_R.pow 2
    have hsq2 : Tendsto (fun R : ℝ => ((largeCellSide2D R c₀ w : ℝ) / R) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_largeCell_div_R hc₀ hw0).pow 2
    have ht := (hsq1.add hsq2).const_mul ((kappaConst .d2 + 2) * (partLossConst / τ ^ 2))
    rw [add_zero, mul_zero] at ht
    exact ht.eventually (ge_mem_nhds hδ'0)
  filter_upwards [h31_ev, eventually_ge_atTop (1 : ℝ), hs_ge1, hs₀.lower_upper,
    eventually_rpow_bounds_smallCell, eventually_rpow_bounds_largeCell hc₀ hw0,
    hslope_ev, hstop_small, hinv_small, htrunc_ev, hchem_ev]
    with R h31R hR1 hsR1 ⟨hs_lo, hs_hi⟩ ⟨hsm_lo, hsm_hi⟩ ⟨hlg_lo, hlg_hi⟩
      ⟨hμ_bd, hslope⟩ hstopR hinvR htruncR hchemR
  intro l l₁ J m hJ hRJ hsup q hq hqIcc hgeo W hWn hWs hWα hWδ ξ hξ
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hR_le_q : R ≤ (q : ℝ) := by
    have := (le_div_iff₀ hR0).mp hqIcc.1
    nlinarith
  have hWstop_q : W.stop ≤ q := by
    unfold Window.stop; rw [hWn, hWs]
    have h1 : ((2 ^ n * s₀ R : ℕ) : ℝ) ≤ R := by
      have hdiv := (div_le_iff₀ hR0).mp (hstopR.trans (min_le_left _ _))
      simpa using hdiv
    exact_mod_cast (h1.trans hR_le_q)
  have hsec8_stop : (728 ^ 3 / (δ / 100) ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ)) ≤ 1 := by
    have h1 : ((W.stop : ℝ) / (q : ℝ)) ≤ ((2 ^ n * s₀ R : ℕ) : ℝ) / R := by
      unfold Window.stop; rw [hWn, hWs]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR0 hR_le_q
    have h2 : ((2 ^ n * s₀ R : ℕ) : ℝ) / R ≤ 1 / (728 ^ 3 / δ' ^ 2 + 728) :=
      hstopR.trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 728 ^ 3 / δ' ^ 2 + 728 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at hm
  have hstep1_small : 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ) ≤ δ := by
    have h1 : (l : ℝ) / (q : ℝ) ≤ (l : ℝ) / R := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR0 hR_le_q
    have h2 : (l₁ : ℝ) / (q : ℝ) ≤ (l₁ : ℝ) / R := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR0 hR_le_q
    have hsum : 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ) ≤
        1 / (l : ℝ) + (l : ℝ) / R + 1 / (l₁ : ℝ) + (l₁ : ℝ) / R := by linarith
    exact hsum.trans (hinvR.trans (min_le_left _ _))
  have hstep1_surf : 10 * (((l : ℝ) + (l₁ : ℝ)) / R) * ((q : ℝ) / R) ≤ 1 := by
    have h1 : ((l : ℝ) + (l₁ : ℝ)) / R ≤ 1 / (10 * max S 1) := by
      have hpos1 : 0 ≤ 1 / (l : ℝ) := by positivity
      have hpos2 : 0 ≤ 1 / (l₁ : ℝ) := by positivity
      have := hinvR.trans (min_le_right _ _)
      linarith [show ((l : ℝ) + (l₁ : ℝ)) / R = (l : ℝ) / R + (l₁ : ℝ) / R by ring]
    have h2 : (q : ℝ) / R ≤ max S 1 := hqIcc.2.trans (le_max_left _ _)
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hm10 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10)
    have hcancel : 10 * (1 / (10 * max S 1) * max S 1) = 1 := by
      have hne : max S 1 ≠ 0 := (lt_max_of_lt_right zero_lt_one).ne'
      field_simp [hne]
    linarith [hm10, hcancel]
  filter_upwards [eventually_ge_atTop (max (max 3 (max (14 * q) (2 ^ (n + 3) * s₀ R)))
      (max (max (100 * l + 7) (100 * l₁ + 7)) ⌈8 / ξ⌉₊))] with L hLbig
  intro _ hEven D K _ _ p p₁ _ _ hp hp₁ u g hg hunit X μ_let _ hexact r hr hrM
  have hL3 : 3 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLbig)
  have hL14q : 14 * q ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hLbig)
  have hL_eq31_sz : 2 ^ (n + 3) * s₀ R ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hLbig)
  have hL_sm : 100 * l + 6 < L := by
    have : 100 * l + 7 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hLbig)
    omega
  have hL_lg : 100 * l₁ + 6 < L := by
    have : 100 * l₁ + 7 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hLbig)
    omega
  have hvol_xi : 8 / (L : ℝ) ≤ ξ := by
    have hL_ge : 8 / ξ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig)))
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    rw [div_le_iff₀ hL0]
    have := (div_le_iff₀ hξ).mp hL_ge
    linarith
  have heq31L : Eq31Pointwise (1 / 10) R n (s₀ R) L :=
    ⟨hn1', hsR1, hs_lo, hs_hi, hL_eq31_sz⟩
  have h31_apply : ∀ (p' l' : ℕ) [NeZero p'], 1 ≤ l' →
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (l' : ℝ) → (l' : ℝ) ≤ R ^ (1 - (1 : ℝ) / 10) →
      CellParams L p' l' →
      ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ 1810 / (q : ℝ)) →
        let s₁ := (q : ℝ) / R;
        let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
        -(δ / 100) * (Absorb.ZCase.weightedKinetic .d2 R χ g + Absorb.ZCase.weightedOccupation χ g +
          s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R suppChi) g) ≤
          D_chiC p' l' W R χ hχ g := by
    intro p' l' _ hl'1 hl'_lo hl'_hi hp' χ hχ hlip
    let T_val : ℝ := Absorb.ZCase.weightedKinetic .d2 R χ g + Absorb.ZCase.weightedOccupation χ g +
        ((q : ℝ) / R)⁻¹ ^ 2 * occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) g
    have hbound : κGain * R ^ 2 * partRemainderXMean2DC p' l' b₀ χ g -
        C31 * δ₃₁ * T_val ≤ D_chiC p' l' W R χ hχ g :=
      h31R n (s₀ R) l' q hn_δ₃₁' hl'1 (by omega) hl'_lo hl'_hi hR_le_q
        W hWn hWs hWα hWδ L hEven heq31L p' hp' χ hχ hlip g
    have hrem_nn : 0 ≤ κGain * R ^ 2 * partRemainderXMean2DC p' l' b₀ χ g :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg R)) (partRemainderXMean2DC_nonneg p' l' b₀ χ g)
    have hterm_nn : 0 ≤ T_val := by
      refine add_nonneg (add_nonneg (Outside.weightedKinetic_nonneg R χ g)
        (Absorb.ZCase.weightedOccupation_nonneg χ g)) (mul_nonneg (sq_nonneg _) ?_)
      unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hC_dom : C31 * δ₃₁ * T_val ≤ (δ / 100) * T_val :=
      mul_le_mul_of_nonneg_right hC31_δ hterm_nn
    change -(δ / 100) * T_val ≤ D_chiC p' l' W R χ hχ g
    linarith only [hbound, hrem_nn, hC_dom]
  exact prop_7_2_finite_2d hEven hL3 hq D hp hp₁ W
    (hWα ▸ hα) (hWα ▸ hα_le1) hJ hRJ (by linarith) hw0 hδ0 hδ_half hτ0 hτ_le hξ
    hM hr hrM hR_le_q hgeo.fine_small (by have := hgeo.fine_large; omega) hgeo.surface
    hWstop_q hL14q hL_sm hL_lg (hslope m hsup) hμ_bd hstep1_small hstep1_surf
    hsec8_stop (by rwa [hWs]) hchemR hvol_xi hg hunit X hexact
    (h31_apply p l hgeo.pos_small hsm_lo hsm_hi hp)
    (h31_apply p₁ l₁ hgeo.pos_large hlg_lo hlg_hi hp₁)

end AsymptoticReduction2D

end SquareTJ.PlanarZ
