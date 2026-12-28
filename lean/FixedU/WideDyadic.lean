-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WidePay
public import FixedU.WideLoad
public import FixedU.WideLimit
public import FixedU.PlanarMain
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open SquareTJ.Wide.SingleLocal SquareTJ.PlanarZ
namespace Marginal.WideCost

variable {L p p₁ q l l₁ kc : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f g : CWave .d2 L} {Q : Sites .d2 L}

set_option maxHeartbeats 2500000 in
/-- The perturbative joining argument. Both remaining estimates involve
only waves and labels of the unperturbed square lattice. -/
theorem join {α c₀ C₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100) (hc : 0 ≤ C₀)
    (hsurf : TwoStrips α c₀) (hlab : LabelEstimate) : DyadicJoin C₀ α c₀ := by
  obtain ⟨ς,C,hς,hς',hC,hs⟩ := hsurf
  obtain ⟨E,hE,hlabel⟩ := hlab
  obtain ⟨B,hB,hload⟩ := bounded_reference hc
  obtain ⟨a,c,w₀,ha,hc',hw₀,hav⟩ := average hc h0 h1 ς hς hς'
  refine ⟨1,le_rfl,?_⟩
  intro C₂ h₂
  let C₁ := max w₀ (max (firstArea a c C C₂ + refArea c C B + fringe) (max (c*E) (refEmpty c E)))
  have h₁ : w₀ ≤ C₁ ∧ firstArea a c C C₂ + refArea c C B + fringe ≤ C₁ ∧
      c*E ≤ C₁ ∧ refEmpty c E ≤ C₁ := by
    simp only [← max_le_iff]; exact le_rfl
  refine ⟨C₁,by linarith only [hw₀,h₁.1],?_⟩
  intro w hw
  have hww := h₁.1.trans hw
  have hw24 := hw₀.trans hww
  have hw0 : 0 < w := by linarith only [hw24]
  let ζ := c₀/w
  have hz : 0 < ζ := div_pos h0 hw0
  have hz1 : ζ ≤ 1 := (div_le_self h0.le (by linarith only [hw24] : 1 ≤ w)).trans (by linarith only [h1])
  obtain ⟨θ,b,d,hθ,hθ',hb,hd,havg⟩ := hav w hww
  obtain ⟨η₀,hη₀,hh⟩ := hlabel w hw24 θ hθ hθ'
  obtain ⟨δ,hδ,hδ1,hμ⟩ := uniform_shift hc hw0 hd
  refine ⟨ς*ζ,η₀,mul_pos hς hz,(mul_le_of_le_one_right hς.le hz1).trans (by linarith only [hς']),hη₀,?_⟩
  intro η hη hη'
  obtain ⟨F,G,hF,hG,hl⟩ := hh η hη hη'
  let Cw := max (1000*w) (max ζ⁻¹ (max (1/ζ^6) (max (firstHigh a c b C w c₀ F G)
    (max (refBad b c F G) (c*(C/ζ))))))
  have hw' : 1000*w ≤ Cw ∧ ζ⁻¹ ≤ Cw ∧ 1/ζ^6 ≤ Cw ∧ firstHigh a c b C w c₀ F G ≤ Cw ∧
      refBad b c F G ≤ Cw ∧ c*(C/ζ) ≤ Cw := by
    simp only [← max_le_iff]; exact le_rfl
  have hprice : Rates C₁ Cw a c b B C C₂ w c₀ ζ E F G :=
    ⟨h₁.2.1,h₁.2.2.1,h₁.2.2.2,hw'.2.2.2.1,hw'.2.2.2.2.1,hw'.2.2.2.2.2⟩
  refine ⟨Cw,δ,hw'.1,hδ,?_⟩
  intro n hn τ hτ S hS
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith only [hw24,hw'.1,hn])
  have hn6 := (div_le_iff₀' (by positivity : 0 < ζ^6)).mp (hw'.2.2.1.trans hn)
  have hstr := hs w hw24 n hn1 hn6 S (hw'.1.trans hS)
  let ε := min 1 (1/w^2)
  have he : 0 < ε := lt_min one_pos (by positivity)
  have he1 : ε ≤ 1 := min_le_left _ _
  have hew : ε ≤ 1/w^2 := min_le_right _ _
  refine ⟨ε,he,?_⟩
  filter_upwards [havg S (by linarith only [hS,hw'.1,hw24]), hload, hμ, hstr,
    small_lengths hw24, eventually_ge_atTop (2:ℝ), eventually_ge_atTop (CrudeApply.occR .d2),
    eventually_ge_atTop (totalBoundary .d2 C₀ 1*w)] with R hA hB' hμ' hT hlen hR hr' hbig
  intro J hj hRJ Z hZ aZ hAZ l l₁ s₀ q hq hper hsq W hWn hWs hWα hWδ
  have hr : 0 < R := by linarith only [hR]
  have hrl : (l:ℝ) ≤ R := by
    have hu : (2*(l:ℝ)+6)*w ≤ R := hlen.2
    nlinarith only [hu,hw24,Nat.cast_nonneg (α := ℝ) l]
  have hqlo := hw'.1.trans hsq.1
  have h8 : 8*l ≤ q := by
    exact_mod_cast (show 8*(l:ℝ) ≤ q by linarith only [hrl,(le_div_iff₀ hr).mp hqlo,mul_le_mul_of_nonneg_right hw24 hr.le,hr])
  obtain ⟨kc,hlo,hhi,hdiv⟩ := dyadic hper
  have haz := exchange_distance hZ hj hc he.le hAZ
  have h1R : 1 ≤ R := by linarith only [hR]
  obtain ⟨hg,hgq,hg',hg'',_⟩ := gap_bounds h1R (by linarith only [hw24]) hrl hqlo
  filter_upwards [hA q kc hq hqlo hsq.2 hlo hhi hdiv,
    hT s₀ q kc hq hqlo (hw'.2.1.trans hsq.1) hsq.2 hlo hhi hdiv W hWn hWs hWα hWδ,
    hB' hj hRJ he1 hZ hAZ haz,hμ',eventually_gt_atTop (2*Z.range),
    eventually_ge_atTop (5*q),eventually_ge_atTop (2*l₁)] with L hjoin hstrip href hsea hZL hL hl₁
  intro _ ht hqL heq K hk hk0 p p₁ _ _ hp hp₁ O hO π hπ m pL ξ hm hP hξ hξ1 v hv hmin
    ψ φ i hi j hj' hψ hφ h1ψ h1φ hφ' Ψ Φ X s γ
  by_cases ho : O.Nonempty ∧ Oᶜ.Nonempty
  · obtain ⟨S₀,hS₀,rfl⟩ := hO
    have hn' := both_nonempty hp hqL hg hgq hS₀ ho.1 ho.2
    obtain ⟨hclose,hbulk⟩ := hsea m hm
    have hcost : seaBulkDefect .d2 L R (shifted .d2 R m C₀) + 2*ε + pL ≤ 4*(1/w^2) := by
      linarith only [hbulk,hew,hP]
    have hcomp := hjoin ht hqL K hk hk0 p hp (by omega) h1R hrl (Nat.le_ceil _) hg' hg''
      S₀ hS₀ _ hclose hn' hZ hZL hj he.le he1 hv haz hRJ rfl hmin
      (by positivity : 0 ≤ 4*(1/w^2)) hξ hcost i hi j hj' ψ φ hψ hφ h1ψ h1φ hφ'
    have hΦ := href ht hv (hm.trans hδ1) hmin hξ1 φ hφ.1 h1φ hφ'
    have hf : nsq Ψ = 1 := (LocalGauge.nsq_gauged (g := v) hv.sq_one hψ.1).trans (by rw [h1ψ,one_pow])
    have hpay := pay ht hj' hφ h1φ hv (g := Φ) rfl hf hΦ hq hqL hL hw24 hR hr' hqlo hp hp₁ (by omega) hl₁
      hk hk0 h0 (by linarith only [h1]) (ζ := ζ) rfl ha (zero_le_one.trans hc') hb hC.le hB.le hE hF hG
      (zero_le_one.trans h₂) hπ ⟨S₀,hS₀,rfl⟩ hn' (hstrip ht hqL heq p p₁ hp hp₁)
      (hl hq hτ hR hrl hqlo hL hqL hp K hk hk0) hprice (fringe_le hw0 hr he1 hbig)
    exact absorb hcomp hpay
  · obtain ⟨hempty,hbase⟩ := WideCost.trivial hq hp hqL h8 hZ hZL ht hr hmin hψ.1 h1ψ ho
    change X = ∅ at hempty
    rw [hempty]
    simp only [Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,Finset.sum_empty]
    exact (sub_le_self _ (mul_nonneg hξ (volume_pos .d2 L hr).le)).trans hbase

theorem all_from_square_estimates {α c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100)
    (hα : alphaMin2D ≤ α) (hα' : α < alphaMax2D)
    (hbody : PositiveGain α) (hsurf : TwoStrips α c₀)
    (hlab : LabelEstimate) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  all_from_planar h0 h1 hα hα' hbody (fun _ hc => join h0 h1 hc hsurf hlab) d

end Marginal.WideCost

end FixedU
