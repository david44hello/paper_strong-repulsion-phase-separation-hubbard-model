-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ChainZ
public import FixedU.Comparison
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface

/-- Deduction for a perturbation with a genuine thermodynamic limit.
The period, slope, and leaf contribution match the actual measurement plan. -/
theorem stable_of_leaf (d : Dim) (ht : ThermoZ d) (hl : LeafLawZ d) : StableLaw d := by
  intro ν C₀ hp hu hC
  obtain ⟨b₀,c,hb₀,hmax,hc,hf⟩ := hl C₀ hC
  let b := min (ν/8) b₀
  have hb : 0 < b := lt_min (by positivity) hb₀
  have hb' : b ≤ b₀ := min_le_right _ _
  have hsmall := hb'.trans_lt hmax
  have hν : 8*b ≤ ν := by linarith only [show b ≤ ν/8 from min_le_left _ _]
  obtain ⟨M,s₀,δ,hM,hs,hd,hd',hleaf⟩ := hf b hb hb'
  have hg : 0 < halfGain d b c := by unfold halfGain; positivity
  obtain ⟨s₁,_,hchain⟩ := chainZ d hC (ε := 1) zero_le_one hb hsmall
    (show 1 ≤ M by omega) hg
  let S := max s₀ s₁
  have hsl : s₀ ≤ S := le_max_left _ _
  have hsr : s₁ ≤ S := le_max_right _ _
  obtain ⟨ε,R₀,hε,hR₀,hfloor⟩ := hleaf (S+1) (by linarith)
  obtain ⟨R₁,_,hch⟩ := hchain (S+1) (by linarith)
  have he := (large_length d).eventually_ge_atTop (max (max R₀ R₁) (1/δ))
  obtain ⟨τ,hτ,hτ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨min τ 1,min ε 1,lt_min hτ zero_lt_one,lt_min hε zero_lt_one,?_⟩
  intro J hj hj' Z hz
  have hJ := hj'.trans (min_le_right _ _)
  have hR := hτ' (show J ∈ Set.Ioc 0 τ from ⟨hj,hj'.trans (min_le_left _ _)⟩)
  have hr := polaronR_pos d (show 0 < 4/J by positivity)
  have hbig : 1 ≤ δ * polaronR d (4/J) := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact (le_max_right _ _).trans hR
  obtain ⟨q,hq,hperiod,hqS⟩ := choose_period hr hd' hbig (hs.trans hsl)
  have hx := cutoff_interior d hj hJ (by positivity : 0 < 8*b) (hν.trans_lt hu)
  obtain ⟨e,he,hcv⟩ := ht J C₀ (min ε 1) hj hC (lt_min hε zero_lt_one) Z hz
  obtain ⟨m,hm⟩ := support_exists hcv hx
  have hl0 := (le_max_left _ _).trans hR
  have hb0 : R₀ ≤ polaronR d (4/J) := (le_max_left _ _).trans hl0
  have hb1 : R₁ ≤ polaronR d (4/J) := (le_max_right _ _).trans hl0
  have hfloor' := hfloor J hj hb0 q hq hperiod ⟨hsl.trans hqS.1,hqS.2⟩
    Z (Perturbation.increase hj hz (min_le_left _ _)) e he hcv m hm
  have hch' := hch J hj hb1 q ⟨hsr.trans hqS.1,hqS.2⟩ Z
    (Perturbation.increase hj hz (min_le_right _ _)) m
  rw [readPayment_halfGain] at hch'
  have hfull := contours_of_plan hj hb hsmall hq (gain_pos d hj hb hc hq)
    (twice_error d J b q).1 hch' hfloor'
  have hz' := pressure_of_contours hj (by positivity : 0 < 8*b) ⟨hx.1.le,hx.2.le⟩ he hm hfull
  have ha := straight_on hcv (excess_zero he) hx hm hz'
  have hρ := Sec1.rhoStarConst_pos d
  have hcut : cutoff d J ν ≤ cutoff d J (8*b) := by unfold cutoff; gcongr
  exact ⟨e,m,he,fun y hy => ha y ⟨hy.1,hy.2.trans hcut⟩⟩

end FixedU
