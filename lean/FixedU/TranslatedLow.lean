-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.AverageDefect
public import FixedU.ShiftEnergy
public import FixedU.BareEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
open WeakExchange.Geometry CellSurface GlueAverage
namespace Marginal.RefCells
variable {L h q m l : ℕ} [NeZero L] {R w τ η ξ J b C₀ ε aZ μ δ : ℝ}
  {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ} {ψ : Vec .d3 L}
  {Z : Perturbation .d3}

theorem translated_low (ht : IsEvenTorusSize L) (hh : h ≤ torusSites .d3 L)
    (hp : ψ ∈ sectorP .d3 L h) (hn : ‖ψ‖ = 1)
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (hj : 0 < J) (hr : R = polaronR .d3 (4/J))
    (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L) (hc : 0 ≤ C₀)
    (ha : |aZ-exchangeDensity 3| ≤ ε) (hb : 0 ≤ b)
    (hd : holeDensity .d3 L h ≤ cutoff .d3 J (8*b))
    (hδ : 0 < δ) (hm : |R^2*μ-kappaConst .d3| ≤ δ/8)
    (hε : ε ≤ δ/8) (hR : 1 ≤ R) (hbig : 8*shortFactor .d3 C₀ / δ ≤ R)
    (t : Sites .d3 L) :
    let Λ := (Finset.univ : Region .d3 L)
    let V := vol .d3 R Λ
    let f := motion g u ψ t
    surfaceZ Z aZ R μ Λ g ψ ≤ δ/8*V →
    nsq f = 1 ∧ occupation .d3 Λ f ≤ rhoStarConst .d3 * V ∧
      surfaceEnergy .d3 R (kappaConst .d3) Λ f ≤ δ*V := by
  intro Λ V f hE
  have ht' := shift_sectorP t (u t) hp
  have hn' := (Spin.pull_norm (hu t) ψ).trans hn
  have hshift := shift_energy (d := .d3) (L := L) (g := g) ht hj Z aZ μ hg (hu t) hp.1
  rw [← hr] at hshift
  have he := bare_energy (d := .d3) (L := L) (g := g) ht hh ht' hn' hg hj hr hA hL hc ha
    hb hd hm (hshift.trans_le hE)
  refine ⟨?_,he.1,he.2.trans (mul_le_mul_of_nonneg_right ?_ (volume_pos .d3 L
    (zero_lt_one.trans_le hR)).le)⟩
  · unfold f motion
    rw [LocalGauge.nsq_gauged (g := g) hg.sq_one ht'.1,hn',one_pow]
  have hb' := (div_le_iff₀ hδ).mp (hbig.trans (le_self_pow₀ hR
    (by decide : Dim.d3.toNat ≠ 0)))
  have hpow := pow_pos (zero_lt_one.trans_le hR) Dim.d3.toNat
  have hcost : shortFactor .d3 C₀ / R^Dim.d3.toNat ≤ δ/8 :=
    (div_le_iff₀ hpow).mpr (by linarith only [hb'])
  have hs := mul_le_of_le_one_right
    (show 0 ≤ δ/8 + shortFactor .d3 C₀ / R^Dim.d3.toNat by unfold shortFactor; positivity)
    (Sec1.rhoStar_lt_one .d3).le
  linarith only [hε,hcost,hs,hδ]

end Marginal.RefCells

end FixedU
