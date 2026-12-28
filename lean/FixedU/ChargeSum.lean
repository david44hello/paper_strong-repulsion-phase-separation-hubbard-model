-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ChargeRate
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage FullCharge Absorb
namespace Marginal.Reference
open RefCells
variable {L q r l m M : ℕ} [NeZero L] {R w b J C C₀ C₂ ς ζ η τ : ℝ}
  {u : Sites .d3 L → Kind} {f : CWave .d3 L}

set_option maxHeartbeats 1800000 in
theorem sum_bound :
    ∃ B D₀ : ℝ, 0 < B ∧ 0 < D₀ ∧
    ∀ {L q r l m M : ℕ} [NeZero L] {R w b J C C₀ C₂ ς ζ η τ : ℝ}
    {u : Sites .d3 L → Kind} {f : CWave .d3 L}
    (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hp : ValidCellParams L m l) (hτ : 0 < τ),
    0 < J → R = polaronR .d3 (4/J) → 0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) →
    0 ≤ b → 0 ≤ η → 2*η ≤ b → 10 ≤ r → r+10 ≤ M →
    D.complexAllowed J b M u f → nsq f = 1 →
    let O := outerRegion .d3 L q u r
    let s := (q:ℝ)/R
    let A := firstConstant C C₀ C₂ ς
    let c := badConstant C₀ ς ζ w η
    let β := Flex.avgBeta hp K q τ η u f
    let γ := ZCase.stateGamma .d3 R C₂ q β f
    budget C C₀ C₂ R w b η ς ζ q O K hp hτ (simple f) ≤
      collarPayment .d3 s w b ((A+1)*(1+(B+16))) ((A+1)*D₀*3^Dim.d3.toNat+c)
        (collarBoundary .d3 q O) (fun z => min (γ z) (s^Dim.d3.toNat)) := by
  obtain ⟨B,D₀,hB,hD,he⟩ := Flex.complexEmpty_collarBoundary_le .d3
  refine ⟨B,D₀,hB,hD,?_⟩
  intro L q r l m M _ R w b J C C₀ C₂ ς ζ η τ u f D K hp hτ hJ hRJ hR hw h42 hb hη hηb
    hr hrM hf hu O s A c β γ
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hw0 := zero_lt_one.trans_le hw
  have hw3 : w ≤ 3*s := by have : 42*w ≤ s := (le_div_iff₀ hR).mpr h42; linarith
  have h21 : 21*w*R ≤ (q:ℝ) := by linarith only [h42,mul_pos hw0 hR]
  have hγ : ∀ z, 0 ≤ γ z := fun z => add_nonneg
    (Flex.avgBeta_nonneg hp K q τ η u f z) (le_max_left _ _)
  have ha : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 24).trans (le_max_left _ _)
  have hc : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  let E := Flex.complexEmpty hp hτ q K η f
  let Y := surfaceCubes .d3 q O
  let F := glueCost .d3 s w A c (16*b) 0 E γ
  have hcost : ∑ z ∈ Y, F z ≤ collarPayment .d3 s w b ((A+1)*(1+(B+16)))
      ((A+1)*D₀*3^Dim.d3.toNat+c) (collarBoundary .d3 q O)
        (fun z => min (γ z) (s^Dim.d3.toNat)) := by
    apply sum_surface_price Y _ (fun z => le_min (hγ z) (by positivity)) hs hw0
      (by positivity) hc hb (by positivity) hD.le
    intro z hz
    apply glueCost_le hs hw0 ha le_rfl (by rw [mul_zero]; positivity) hb hB.le hD.le E γ z hγ
    have h := he hp D K hτ hJ hRJ hR hw hw3 hb hη hηb hr hrM hf hu z
      (surfaceCubes_subset_collarBoundary O hz)
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hD.le))
    exact Finset.sum_le_sum fun y hy => min_le_min_right _ (by
      rw [on_collar D K hp hτ hw0 hR h21 hr hrM hf
        (show y ∈ collarBoundary .d3 q O from Finset.mem_biUnion.mpr ⟨z,hz,hy⟩)]
      exact le_add_of_nonneg_right (le_max_left _ _))
  refine le_trans ?_ hcost
  unfold budget
  dsimp only
  rw [firstPrice, area, mul_left_comm _ ((surfaceCubes .d3 q O).card:ℝ),
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  have hz' := (Finset.mem_filter.mp hz).1
  let a := Cube.hotRate .d3 C₀
  let e := Cube.coldRate .d3
  let H := totalBadFactor .d3 w ς ζ 24
  let c₀ := Cube.defectRate a e H ς w η
  let X := recordBeta hp hτ q K η (simple f) z + Cube.surplus R C₂ q (simple f) z
  have hX : X ≤ γ z := by
    have hb' : recordBeta hp hτ q K η (simple f) z = β z :=
      on_collar D K hp hτ hw0 hR h21 hr hrM hf (surfaceCubes_subset_collarBoundary O hz)
    exact add_le_add hb'.le (surplus_le D hu C₂ R hz')
  have hX0 : 0 ≤ X := add_nonneg (recordBeta_nonneg ..) (le_max_right _ _)
  have hc₀ : c₀ ≤ c := le_max_right _ _
  have he₁ : e * Cube.emptyRate .d3 ≤ A :=
    (le_max_left _ _).trans (le_max_right _ _)
  have he₀ : 0 ≤ E z := RefCells.empty_nonneg hp hτ q K η (simple f) z hR
  have h₁ := mul_le_mul_of_nonneg_right (per_area hw0 hb C C₀ C₂ ς) (sq_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he₁ hs.le) he₀
  have h₃ := mul_le_mul (div_le_div_of_nonneg_right hc₀ hs.le) (min_le_min_right (s^3) hX)
    (le_min hX0 (by positivity)) (div_nonneg hc hs.le)
  change Cube.areaRate a e ς C₂ / w * s^2 + (e * Cube.emptyRate .d3)/s * E z +
      c₀/s*min X (s^3) + boundaryLoss C ς w b * s^2 ≤
    (A/w + A*(16*b) + c*0) * s^2 + A/s * E z + c/s * min (γ z) (s^3)
  rw [mul_zero,add_zero]
  rw [add_mul] at h₁
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add h₁ h₂) h₃)
  unfold a e
  ring

end Marginal.Reference

end FixedU
