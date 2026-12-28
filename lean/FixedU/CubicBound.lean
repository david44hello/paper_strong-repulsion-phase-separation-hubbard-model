-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReadySurface
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage FullCharge
namespace Marginal.Reference
open RefCells
variable {C₀ : ℝ}

set_option maxHeartbeats 1500000 in
/-- The cubic joining estimate with no reference hypotheses. The
coefficient in the strip price is chosen before all geometric parameters,
and is independent of the density deficit and the strip width. -/
theorem cubic (hc : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b w ς ζ : ℝ}, 0 < b → b < 1/8 → 24 ≤ w →
    0 < ς → ς < 1 → CrudeApply.pathConst .d3 * ς ≤ 1/2 →
    ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4 →
    0 < ζ → ζ*w ≤ 1/100 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {C₂ η : ℝ}, 0 ≤ C₂ → 0 < η → η ≤ η₀ →
    ∃ S₀ ε₀ τ₀ : ℝ, 1000*w ≤ S₀ ∧ 0 < ε₀ ∧ 0 < τ₀ ∧
    ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ₀ → ∀ᶠ R : ℝ in atTop,
    ∀ {J ε : ℝ}, 0 < J → R = polaronR .d3 (4/J) → 0 ≤ ε → ε ≤ ε₀ →
    ∀ Z : Perturbation .d3, Z.Admissible J C₀ ε →
    ∀ aZ : ℝ, Spin.ExchangeLimit Z J aZ → |aZ-exchangeDensity 3| ≤ ε →
    ∀ e : ℝ → ℝ, HasLimit .d3 (Z.excess J) e →
    ∀ μ : ℝ, Supports e (cutoff .d3 J (8*b)) μ →
    let P := pressure e (cutoff .d3 J (8*b)) μ / J
    let l := Exterior.side R
    ∀ (q : ℕ) (hq : 2 ≤ q), S₀ ≤ (q:ℝ)/R → CorrectPeriod R (ς*ζ) q →
    w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
    Exterior.Geometry R w q l (Exterior.readings R) →
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    Clean Z C C₀ C₂ J aZ μ P b w ς ζ η hτ hq ξ L := by
  obtain ⟨C,hC,hcmp⟩ := cubic_join hc
  obtain ⟨e₀,he₀,hbad⟩ := Flex.bad_eventually (α := HubbardTexture.alpha0)
    (by norm_num [thetaVal,HubbardTexture.alpha0]) (by norm_num [HubbardTexture.alpha0])
    Flex.fixed_at_ratio
  refine ⟨C,hC,?_⟩
  intro b w ς ζ hb hb8 hw hς hs hpath hshell hζ hζw
  have hw' : 0 < w := by linarith
  have hρ := Sec1.rhoStarConst_pos .d3
  obtain ⟨t,r,ht,hr,H⟩ := hcmp hb hb8 hw hς hs hpath hshell hζ hζw
  let η' := min t (rhoStarConst .d3 / 4)
  have hη' : 0 < η' := lt_min ht (by positivity)
  have hηρ : 2*η' < rhoStarConst .d3 := by
    linarith only [show η' ≤ rhoStarConst .d3 / 4 from min_le_right _ _,hρ]
  refine ⟨min e₀ (min (cellsEta0 .d3 w η' / 2) (b * rhoStarConst .d3 / 2)),
    lt_min he₀ (lt_min (half_pos (cellsEta0_pos .d3 hw'.le hη')) (by positivity)),?_⟩
  intro C₂ η h₂ hη he
  obtain ⟨he',hsmall,hb'⟩ := (show η ≤ e₀ ∧ η ≤ cellsEta0 .d3 w η'/2 ∧ η ≤ b*rhoStarConst .d3/2 by
    simpa only [le_min_iff] using he)
  obtain ⟨S₀,hS₀,hsb⟩ := hbad hb hb8 (by linarith : 8 ≤ w) hη he'
  obtain ⟨δ,τ₀,hδ,_,hτ₀,hdef⟩ := hsb _ (RefCells.tolerance_pos .d3 hw' hb hη ς ζ)
  have hd8 : 0 < δ/8 := by positivity
  obtain ⟨r',T,hr',hT,hscale⟩ := shifted_scale .d3 (by positivity : 0 < 8*b)
    (by linarith) hc hd8 one_pos
  refine ⟨S₀,min r (min r' (δ/8)),τ₀,hS₀,lt_min hr (lt_min hr' hd8),hτ₀,?_⟩
  intro τ hτ htau
  filter_upwards [H h₂ hη' (min_le_left _ _) hηρ hη (by linarith only [hsmall]) hb' hτ,
    hdef τ hτ htau, eventually_ge_atTop T,eventually_ge_atTop (8*shortFactor .d3 C₀ / δ)]
    with R hjc hdeft hT' hbig
  intro J ε hj hR hε heps Z hZ aZ hlim haZ e hel μ hm P l q hq hq' hper hl hu hgeo ξ hξ
  obtain ⟨h₁,h₂',h₃⟩ := (show ε ≤ r ∧ ε ≤ r' ∧ ε ≤ δ/8 by simpa only [le_min_iff] using heps)
  have hsmall' := hscale hj h₂' (hR ▸ hT') Z hZ e hel μ hm
  let x := min ξ (δ/8)
  have hx : 0 < x := lt_min hξ hd8
  let _ : NeZero (Exterior.readings R) := ⟨by have := hgeo.read; omega⟩
  filter_upwards [hjc hj hR hε h₁ Z hZ aZ hlim haZ e hel μ hm q hq (hS₀.trans hq') hper hl hu x hx,
    hdeft hj hR q hq' hgeo, eventually_ge_atTop (3*q),eventually_gt_atTop (2*Z.range)]
    with L hjoin hbadL h3 hL
  intro inst htL hqL
  have hm' : |R^2 * μ - kappaConst .d3| ≤ δ/8 := by rw [hR]; exact hsmall'.2.1
  intro g hg m k hp K
  exact clean_of_comparison htL h3 hj hR hZ hL hc haZ hb hw' hη hδ hm' h₃
    (hT.trans hT') hbig hsmall'.2.2.2.2.1.1 (min_le_left _ _) (min_le_right _ _)
    (fun [_] => hbadL htL) (hjoin htL hqL) (k := k) hg hp K

end Marginal.Reference

end FixedU
