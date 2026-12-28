-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Divisible
public import FixedU.ThermoZProof
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface

/-- All base widths in one compact interval use common thresholds in U.
The reading depth and the test side can therefore be chosen afterwards. -/
def Selected (d : Dim) (ν U C b c : ℝ) (M q : ℕ) : Prop :=
  let J := exchangeJ U
  ∃ (Z : Perturbation d) (e : ℝ → ℝ) (m : ℝ),
    Built Z U C ∧ HasLimit d (Z.excess J) e ∧ 0 ≤ m ∧
    (∀ y ∈ Set.Icc (0:ℝ) (edge d U ν), e y = m*y) ∧
    PlanCharge Z J b m (readPayment d J c q) q M (fun k => 2 * readError d J b q k) ∧
    PlanFloor Z J b m 0 (readPayment d J c q) q M

theorem select_plans (d : Dim) (hRot : RotationLaw d) (hLeaf : LeafLawZ d)
    {ν : ℝ} (hn : 0 < ν) (hn' : ν < 1) :
    ∃ (C b c S δ : ℝ) (M : ℕ), 0 < C ∧ 0 < b ∧ b < 1/8 ∧ 16*b ≤ ν ∧
      0 < c ∧ 1 ≤ S ∧ δ ≤ 1/2 ∧
      ∀ᶠ U : ℝ in atTop, 1 ≤ δ * polaronR d U ∧
      ∀ q : ℕ, 0 < q → CorrectPeriod (polaronR d U) δ q →
        (q:ℝ)/polaronR d U ∈ Set.Icc S (4*S+1) → Selected d ν U C b c M q := by
  obtain ⟨C₀,C,hC₀,hC,hrot⟩ := hRot
  obtain ⟨b₀,c,hb₀,hmax,hc,hf⟩ := hLeaf C₀ hC₀
  let b := min (ν/16) b₀
  have hb : 0 < b := lt_min (by positivity) hb₀
  have hb' : b ≤ b₀ := min_le_right _ _
  have hsmall := hb'.trans_lt hmax
  have hν : 16*b ≤ ν := by linarith only [show b ≤ ν/16 from min_le_left _ _]
  obtain ⟨M,s₀,δ,hM,hs,hd,hd',hleaf⟩ := hf b hb hb'
  have hg : 0 < halfGain d b c := by unfold halfGain; positivity
  obtain ⟨s₁,_,hchain⟩ := chainZ d hC₀ (ε := 1) zero_le_one hb hsmall
    (show 1 ≤ M by omega) hg
  let S := max s₀ s₁
  have hsl : s₀ ≤ S := le_max_left _ _
  have hsr : s₁ ≤ S := le_max_right _ _
  obtain ⟨ε,R₀,hε,_,hfloor⟩ := hleaf (4*S+1) (by linarith)
  obtain ⟨R₁,_,hch⟩ := hchain (4*S+1) (by linarith)
  refine ⟨C,b,halfGain d b c,S,δ,M,hC,hb,hsmall,hν,hg,hs.trans hsl,hd',?_⟩
  have hz := zSmall.const_mul C
  rw [mul_zero] at hz
  have hj1 : ∀ᶠ J : ℝ in 𝓝[>] 0, J < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hR := (large_length d).eventually_ge_atTop (max (max R₀ R₁) (1/δ))
  filter_upwards [hrot, eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*C),
    hz.eventually (gt_mem_nhds (lt_min hε zero_lt_one)),small_exchange.eventually hj1,
    small_exchange.eventually hR,edge_small d hn hn',slope_nonneg_at_top d hn hn',
    double_remainder] with U hU hp hu ht hj' hr hcut hnn htol
  let J := exchangeJ U
  have hj : 0 < J := div_pos (by norm_num) hp
  have hinv : 4/J = U := exchange_of_inverse U
  change max (max R₀ R₁) (1/δ) ≤ polaronR d (4/J) at hr
  constructor
  · rw [← hinv,mul_comm,← div_le_iff₀ hd]
    exact (le_max_right _ _).trans hr
  intro q hq hper hwidth
  rw [← hinv] at hper hwidth
  obtain ⟨Z,hZ,hB⟩ := hU
  have hbuild : Built Z U C := hB
  have hpert := Perturbation.increase hj hZ ht.le
  obtain ⟨e,he,hcv⟩ := thermoZ_proof d J C₀ (min ε 1) hj hC₀ (lt_min hε zero_lt_one) Z hpert
  have hx := cutoff_interior d hj hj'.le (by positivity : 0 < 8*b) (by linarith)
  obtain ⟨m,hm⟩ := support_exists hcv hx
  have hleft := (le_max_left _ _).trans hr
  have hf' := hfloor J hj ((le_max_left _ _).trans hleft) q hq hper
    ⟨hsl.trans hwidth.1,hwidth.2⟩ Z (Perturbation.increase hj hpert (min_le_left _ _))
    e he hcv m hm
  have hch' := hch J hj ((le_max_right _ _).trans hleft) q
    ⟨hsr.trans hwidth.1,hwidth.2⟩ Z (Perturbation.increase hj hpert (min_le_right _ _)) m
  rw [← readPayment_halfGain] at hf'
  have hpay : 0 < readPayment d J (halfGain d b c) q := by
    rw [readPayment_halfGain]
    exact gain_pos d hj hb hc hq
  have hfull := contours_of_plan hj hb hsmall hq hpay (twice_error d J b q).1 hch' hf'
  have hp0 := pressure_of_contours hj (by positivity : 0 < 8*b)
    ⟨hx.1.le,hx.2.le⟩ he hm hfull
  rw [hp0] at hf'
  have ha := straight_on hcv (excess_zero he) hx hm hp0
  have hρ := Sec1.rhoStarConst_pos d
  have hnu : 8*b ≤ ν := by linarith
  have hh : cutoff d J ν ≤ cutoff d J (8*b) := by unfold cutoff; gcongr
  have hline : ∀ y ∈ Set.Icc (0:ℝ) (edge d U ν), e y = m*y :=
    fun y hy => ha y ⟨hy.1,hy.2.trans hh⟩
  exact ⟨Z,e,m,hbuild,he,hnn m (hbuild.good_slope hp hu htol hcut.2 he hline),hline,hch',hf'⟩

end FixedU
