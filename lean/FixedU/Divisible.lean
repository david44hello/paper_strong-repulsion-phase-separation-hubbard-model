-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WindowMargins
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {U C ν ε ε' a b m c : ℝ} {q k r M : ℕ} {Z : Perturbation d}

/-- Deduction on a divisible torus, uniform over every sector below
the cutoff. The margin and amplification bounds have separate roles. -/
theorem divisible_of_plan (hu : 0 < U) (hC : 0 < C) (huC : 4*C ≤ U)
    (hUm : C + 2*d.toReal - m ≤ U) (hε : 0 < ε') (hb : 0 < b) (hb' : b ≤ 1/8)
    (hq : 0 < q) (hc : 0 < c) (ha : 0 < a)
    (hr : enoughInside d b q k r) (hmargin : Margins d ν ε ε' a b)
    (hB : Built Z U C) (hcut : edge d U ν ≤ 1)
    {e : ℝ → ℝ} (ht : HasLimit d (Z.excess (exchangeJ U)) e)
    (haff : ∀ x ∈ Set.Icc (0:ℝ) (edge d U ν), e x = m*x)
    (hch : PlanCharge Z (exchangeJ U) b m c q M (fun i => 2*readError d (exchangeJ U) b q i))
    (hf : PlanFloor Z (exchangeJ U) b m 0 c q M) :
    let J := exchangeJ U
    let N := blockSide q (k+r)
    let ℓ := width d J N
    let s := a * ℓ ^ d.toNat
    1 ≤ ℓ →
    (C/U * (N:ℝ)^d.toNat / s)^2 ≤ ε/32 →
    (N:ℝ)^d.toNat * (4 * remainder U / U) ≤ ε/32 * s →
    Count.amount d J b ε' c q k r * (2*readError d J b q k + 5 * remainder U) ≤ ε/32 →
    DivisibleBound d N U ν ε ℓ := by
  intro J N ℓ s hl hδ hd hA
  have hJ : 0 < J := div_pos (by norm_num) hu
  have hη : 0 < remainder U := Real.exp_pos _
  have hsp : 0 < s := mul_pos ha (pow_pos (zero_lt_one.trans_le hl) _)
  have hpos : 0 ≤ Count.amount d J b ε' c q k r :=
    (div_pos (Count.cost_pos d hJ hb hε hq k r) hc).le
  obtain ⟨u,t,ht0,hl1,hu1,hl2,hu2⟩ := hmargin ℓ hl
  have htrial := Count.projected_at_top hJ hb hb' hr hε hc hη hl2 hu2 hch hf
  filter_upwards [hB,htrial,uniform_affine ht hcut haff hη] with L hrot hv hz
  intro inst hL hdiv h hh hρ ψ hg
  obtain ⟨Y,hY,hmove⟩ := hrot hL
  have hNL := Nat.le_of_dvd (NeZero.pos L) hdiv
  refine (hY.near_middle hmove hu huC hUm hNL hpos ht0 hsp hl1 hu1 hδ hd hA
    (hv hL hdiv) hh (hz hL h hh hρ) hg hC).trans_eq ?_
  ring

end FixedU
