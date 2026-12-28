-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PadTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface

variable {d : Dim} {U C ν ε ε' a ℓ b : ℝ} {q : ℕ} {Z : Perturbation d}

def Built (Z : Perturbation d) (U C : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∃ B : Rotation d L, Physical B Z U C ∧ SiteMotion B U C

lemma Built.compare (h : Built Z U C) (hp : 0 < U) (hu : 4*C ≤ U) :
    SectorComparison d U Z := by
  filter_upwards [h] with L hL
  intro inst ht k hk
  obtain ⟨B,hB,_⟩ := hL ht
  exact (hB.energies hp hu k hk).2.2

lemma Built.good_slope (h : Built Z U C) (hp : 0 < U) (hu : 4*C ≤ U)
    (he : 2 * remainder U ≤ tolerance U) (hc : edge d U ν ≤ 1)
    {e : ℝ → ℝ} {m : ℝ} (ht : HasLimit d (Z.excess (exchangeJ U)) e)
    (ha : ∀ x ∈ Set.Icc (0:ℝ) (edge d U ν), e x = m * x) : GoodSlope d ν U m := by
  intro x hx
  rw [← ha x hx]
  exact (transfer_limit (h.compare hp hu) ht ⟨hx.1,hx.2.trans hc⟩).trans he

/-- Margin parameters chosen before the side and the repulsion. -/
def Margins (d : Dim) (ν ε ε' a b : ℝ) : Prop :=
  ∀ ℓ : ℝ, 1 ≤ ℓ →
    let H := rhoStarConst d * ℓ ^ d.toNat
    let s := a * ℓ ^ d.toNat
    ∃ u r : ℝ, 0 ≤ r ∧ u-r ≤ ε*H ∧ (1-ν)*H ≤ u+r ∧
      ε'*H ≤ u-(r+s+s) ∧ u+(r+s+s) ≤ (1-8*b)*H

theorem choose_margins (d : Dim) (hn : 0 < ν) (hn' : ν < 1) (he : 0 < ε)
    (hb : 16*b ≤ ν) :
    ∃ ε' a : ℝ, 0 < ε' ∧ 0 < a ∧ Margins d ν ε ε' a b := by
  let t := min ε (1-ν)
  have ht := lt_min he (sub_pos.mpr hn')
  let v := min t ν / 8
  have hv : 0 < v := div_pos (lt_min ht hn) (by norm_num)
  have hρ := Sec1.rhoStarConst_pos d
  refine ⟨t/2,v * rhoStarConst d,half_pos ht,mul_pos hv hρ,?_⟩
  intro ℓ hl H s
  have hl' := zero_lt_one.trans_le hl
  have hH : 0 < H := mul_pos hρ (pow_pos hl' _)
  have hs : s = v * H := mul_assoc _ _ _
  have ht' : t ≤ 1-ν := min_le_right _ _
  have ha : t ≤ ε := min_le_left _ _
  have hv1 : 8*v ≤ t := by unfold v; linarith [min_le_left t ν]
  have hv2 : 8*v ≤ ν := by unfold v; linarith [min_le_right t ν]
  have h1 := mul_le_mul_of_nonneg_right ht' hH.le
  have h2 := mul_le_mul_of_nonneg_right ha hH.le
  have h3 := mul_le_mul_of_nonneg_right hv1 hH.le
  have h4 := mul_le_mul_of_nonneg_right hv2 hH.le
  have h5 := mul_le_mul_of_nonneg_right hb hH.le
  have h6 := mul_pos hv hH
  refine ⟨(t*H+(1-ν)*H)/2,((1-ν)*H-t*H)/2,?_⟩
  rw [hs]
  constructor
  · linarith only [h1]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h1,h2,h3,h4,h5,h6]

end FixedU
