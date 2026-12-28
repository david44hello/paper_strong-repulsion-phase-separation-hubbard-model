-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SlopeZ
public import FixedU.ShiftTrial
public import WeakExchange.GlueAverageScales
public import WeakExchange.FullChargeDrawScales
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

open GluePrice GlueAverage FullCharge CellSurface

variable {d : Dim} {L q b l : ℕ} [NeZero L] {J C₀ ε p aZ m R w ς ζ η : ℝ}

/-- Shift the trial chemical potential while retaining the small pressure
at the true supporting line. All parameters are fixed before the volume. -/
theorem shifted_scale (d : Dim) {ν δ σ : ℝ} (hν : 0 < ν) (hν' : ν < 1)
    (hc : 0 ≤ C₀) (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 1 ≤ R₀ ∧
    ∀ {J ε : ℝ}, 0 < J → ε ≤ ε₀ → R₀ ≤ polaronR d (4/J) →
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε →
    ∀ e : ℝ → ℝ, HasLimit d (Z.excess J) e →
    ∀ m : ℝ, Supports e (cutoff d J ν) m →
      let R := polaronR d (4/J)
      let μ := shifted d R m C₀
      cutoff d J ν ∈ Set.Icc (0:ℝ) 1 ∧ |R^2*m-kappaConst d| ≤ δ ∧
      0 ≤ μ ∧ |μ-kappaConst d| ≤ δ ∧ pressure e (cutoff d J ν) m / J ∈ Set.Icc 0 σ ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], seaBulkDefect d L R μ ≤ σ := by
  obtain ⟨R₁,δ₁,_,hd,hsea⟩ := seaBulkDefect_eventually_le d hσ
  let a := min σ (min (δ/2) (min (δ₁/2) (kappaConst d/2)))
  have ha : 0 < a := lt_min hσ (lt_min (half_pos hδ)
    (lt_min (half_pos hd) (half_pos (Sec1.kappaConst_pos d))))
  obtain ⟨e₀,he₀,h⟩ := slopeZ d (ζ := a*ν) hν hν' hc (by positivity)
  obtain ⟨t,ht,hj⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  let B := shortFactor d C₀
  refine ⟨e₀,max 1 (max (1/t) (max (B/a) R₁)),he₀,le_max_left _ _,?_⟩
  intro J ε hJ hε hR Z hz e hel m hm R μ
  obtain ⟨hr,h₁,h₂,h₃⟩ := (show 1 ≤ R ∧ 1/t ≤ R ∧ B/a ≤ R ∧ R₁ ≤ R by
    simpa only [max_le_iff] using hR)
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have hJ' : J ≤ 1/R := GlueAverage.exchange_le hr hJ rfl
  have hJt : J ≤ t := hJ'.trans ((div_le_iff₀ hr0).mpr ((div_le_iff₀' ht).mp h₁))
  have hx := cutoff_interior d hJ (hJ'.trans ((one_div_le_one_div_of_le one_pos hr).trans_eq
    (by norm_num))) hν hν'
  have hsl := hj (show J ∈ Set.Ioc 0 t from ⟨hJ,hJt⟩) Z (Perturbation.increase hJ hz hε) e hel m hm
  rw [mul_div_cancel_right₀ _ hν.ne'] at hsl
  have hb : B / R^d.toNat ≤ a :=
    (div_le_iff₀ (by positivity : 0 < R^d.toNat)).mpr
      ((div_le_iff₀' ha).mp (h₂.trans (le_self_pow₀ hr (by cases d <;> decide))))
  have hb0 : 0 ≤ B / R^d.toNat := by unfold B shortFactor; positivity
  have hab : a ≤ σ ∧ a ≤ δ/2 ∧ a ≤ δ₁/2 ∧ a ≤ kappaConst d/2 := by
    rw [← le_min_iff,← le_min_iff,← le_min_iff]
  have hs : |R^2*m-kappaConst d| ≤ a := hsl.1
  have hμ : |μ-kappaConst d| ≤ 2*a := by
    change |R^2*m-B/R^d.toNat-kappaConst d| ≤ _
    rw [abs_le] at hs ⊢
    constructor <;> linarith
  have hμ0 := (abs_le.mp hμ).1
  obtain ⟨L₀,_,hbig⟩ := hsea R μ h₃ (hμ.trans (by linarith [hab.2.2.1]))
  refine ⟨⟨hx.1.le,hx.2.le⟩,hs.trans (by linarith [hab.2.1]),
    by linarith [hab.2.2.2],hμ.trans (by linarith [hab.2.1]),
    ⟨hsl.2.1,hsl.2.2.trans hab.1⟩,?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL
  exact hbig L hL

end Marginal

end FixedU
