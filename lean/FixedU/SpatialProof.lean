-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Selected
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface

/-- Theorem 1.3 from the same leaf estimate as the energy proof, the
effective interaction, and control of the rotation on a single site.
The error constants and thresholds are uniform in the requested side. -/
theorem space_of_rotation_leaf (d : Dim) (hRot : RotationLaw d)
    (hLeaf : LeafLawZ d) : SpaceLaw d := by
  intro ν ε hn hn' he _
  obtain ⟨C,b,c,S,δ,M,hC,hb,hb',hν,hc,hS,hδ,hplans⟩ :=
    select_plans d hRot hLeaf hn hn'
  obtain ⟨ε',a,he',ha,hmargin⟩ := choose_margins d hn hn' he hν
  obtain ⟨r,hr⟩ := choose_test_ratio d hb
  obtain ⟨B,hB,hcharge⟩ := charge_scale d hC ha
  obtain ⟨G,hG,hamp⟩ := Count.uniform_amount d
    (show 1 ≤ 4*S+1 by linarith) hb he' hc r
  obtain ⟨t₀,ht₀,hsmall⟩ := spatial_small (lt_max_of_lt_left hB : 0 < max B G)
    (show 0 < ε/32 by positivity)
  refine ⟨max t₀ (S * 4^r),lt_max_of_lt_left ht₀,?_⟩
  filter_upwards [hplans,hcharge,hsmall,edge_small d hn hn',eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4*C),eventually_ge_atTop (C + 2*d.toReal)] with
    U hu hch hbound hcut hp hU hU'
  intro t ht
  have hs := (le_max_right _ _).trans ht.1
  have hR := polaronR_pos d hp
  obtain ⟨q,k,hq,hper,hbase,hside⟩ := test_side r hR hδ hu.1 hS hs
  have hsel := hu.2 q hq hper hbase
  obtain ⟨Z,e,m,hbuild,hl,hm,hline,hpay,hfloor⟩ := hsel
  let N := blockSide q (k+r)
  let J := exchangeJ U
  let ℓ := width d J N
  have hj : 0 < J := div_pos (by norm_num) hp
  have hinv : 4/J = U := exchange_of_inverse U
  have hℓ : ℓ ∈ Set.Icc t (2*t) := by unfold ℓ width; rw [hinv]; exact hside
  have hℓ' : 1 ≤ ℓ := (one_le_mul_of_one_le_of_one_le hS (one_le_pow₀
    (by norm_num : (1:ℝ) ≤ 4))).trans (hs.trans hℓ.1)
  have heq : ℓ * polaronR d U = N := by
    unfold ℓ width
    rw [hinv,div_mul_cancel₀ _ hR.ne']
  have hN := blockSide_pos hq (k+r)
  have htest := hbound t ⟨(le_max_left _ _).trans ht.1,ht.2⟩ ℓ hℓ
  have hB' := (spatial_mono (le_max_left B G) hp (zero_lt_one.trans_le hℓ')).trans htest
  have hG' := (spatial_mono (le_max_right B G) hp (zero_lt_one.trans_le hℓ')).trans htest
  obtain ⟨h1,h2⟩ := hch ℓ hℓ' N heq
  have h3 := hamp U hp q hq (by
    change width d J q ∈ _
    unfold width
    rw [hinv]
    exact ⟨hS.trans hbase.1,hbase.2⟩) k
  have hcost : 0 < readPayment d J c q := by
    have hs' : 0 < width d J q := div_pos (Nat.cast_pos.mpr hq) (polaronR_pos d (by positivity))
    have hr' := polaronR_pos d (show 0 < 4/J by positivity)
    unfold readPayment
    positivity
  refine ⟨ℓ,hℓ,N,hN,heq,all_volumes hp he hN ?_⟩
  exact divisible_of_plan hp hC hU (by linarith only [hm,hU']) he' hb hb'.le hq hcost ha
    (hr q k) hmargin hbuild hcut.2 hl hline hpay hfloor hℓ' (h1.trans hB')
    (h2.trans (mul_le_mul_of_nonneg_right hB' (by
      exact mul_nonneg ha.le (pow_nonneg (zero_lt_one.trans_le hℓ').le _))))
    (h3.trans hG')

end FixedU
