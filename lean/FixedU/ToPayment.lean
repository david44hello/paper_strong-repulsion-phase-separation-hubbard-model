-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.EdgePayment
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage FullCharge Absorb
namespace Marginal.Reference
open RefCells
variable {L q r l m M : ℕ} [NeZero L] {R w b J C C₀ C₂ ς ζ η τ μ aZ ε p ξ a c : ℝ}
  {u : Sites .d3 L → Kind} {f : CWave .d3 L}
  {g : TJConf (V .d3 L) → ℝ} {ψ : Vec .d3 L} {Z : Perturbation .d3}

set_option maxHeartbeats 1200000 in
theorem to_payment :
    ∃ B D₀ : ℝ, 0 < B ∧ 0 < D₀ ∧
    ∀ {L q r l m M h : ℕ} [NeZero L] {R w b J C C₀ C₂ ς ζ η τ μ aZ ε p ξ a c : ℝ}
    {u : Sites .d3 L → Kind} {g : TJConf (V .d3 L) → ℝ} {ψ : Vec .d3 L} {Z : Perturbation .d3}
    (hq : 2 ≤ q) (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hp : CellParams L m l) (hτ : 0 < τ),
    0 < J → R = polaronR .d3 (4/J) → 0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) →
    l = Exterior.side R → 8*l ≤ q → K.k ∣ q → K.offset = 0 →
    0 ≤ b → 0 ≤ η → 2*η ≤ b → 10 ≤ r → r+10 ≤ M →
    let A := firstConstant C C₀ C₂ ς
    (A+1)*(1+(B+16)) ≤ a → (A+1)*D₀*3^Dim.d3.toNat+badConstant C₀ ς ζ w η ≤ c →
    Z.Admissible J C₀ ε → 2*Z.range < L → IsEvenTorusSize L →
    h ≤ torusSites .d3 L → ψ ∈ sectorP .d3 L h → ‖ψ‖ = 1 → IsLocalGauge (torusGraph 3 L) g →
    D.complexAllowed J b M u (LocalGauge.gauged g ψ) →
    0 < ξ →
    (-p-ξ) * vol .d3 R (Finset.univ : Region .d3 L) ≤ surfaceZ Z aZ R μ Finset.univ g ψ →
    Clean Z C C₀ C₂ J aZ μ p b w ς ζ η hτ hq ξ L →
    let f := LocalGauge.gauged g ψ
    let β := Flex.avgBeta (validCellParams_iff_cellParams.mpr hp) K q τ η u f
    let O := outerRegion .d3 L q u r
    let π := Exterior.law hq m l O
    Payment q R w b a c C₂ p ξ O β f (π.mean fun I => surfaceZ Z aZ R μ I g ψ) := by
  obtain ⟨B,D₀,hB,hD,hsum⟩ := sum_bound
  refine ⟨B,D₀,hB,hD,?_⟩
  intro L q r l m M h _ R w b J C C₀ C₂ ς ζ η τ μ aZ ε p ξ a c u g ψ Z hq D K hp hτ hJ hRJ
    hR hw h42 hl hlq hk hK hb hη hηb hr hrM A ha hc hZ hL ht hh hψ h1 hg hf hξ hmin hj f β O π
  have hw0 := zero_lt_one.trans_le hw
  have hs : 0 < (q:ℝ)/R := div_pos (Nat.cast_pos.mpr D.positive) hR
  have ha0 : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 24).trans (le_max_left _ _)
  have hc' : 0 ≤ badConstant C₀ ς ζ w η := zero_le_one.trans (le_max_left _ _)
  have hca := (show 0 ≤ (A+1)*(1+(B+16)) by positivity).trans ha
  have hcc := (show 0 ≤ (A+1)*D₀*3^Dim.d3.toNat+badConstant C₀ ς ζ w η by positivity).trans hc
  let γ := ZCase.stateGamma .d3 R C₂ q β f
  let F := fun z => min (γ z) (((q:ℝ)/R)^3)
  have hF : ∀ z, 0 ≤ F z := fun z => le_min
    (add_nonneg (Flex.avgBeta_nonneg ..) (le_max_left _ _)) (by positivity)
  unfold Payment
  dsimp only
  by_cases ho : O.Nonempty ∧ Oᶜ.Nonempty
  · let hv := validCellParams_iff_cellParams.mpr hp
    have hn : nsq f = 1 := by
      exact (LocalGauge.nsq_gauged (g := g) hg.sq_one hψ.1).trans (by rw [h1,one_pow])
    have hpr := hsum (C := C) (C₀ := C₀) (C₂ := C₂) (ς := ς) (ζ := ζ) D K hv hτ hJ hRJ hR hw
      h42 hb hη hηb hr hrM hf hn
    have hfee := hpr.trans (Exterior.fee_mono _ hs hw0 hb ha hc hcc hF (fun _ => le_rfl))
    have hvol : π.mean (vol .d3 R) = vol .d3 R O :=
      section8Law_mean_vol hp (by have := Nat.le_of_dvd (NeZero.pos L) D.divides; omega)
        R (quarticShiftWeights_valid Dim.d3.toNat hq) _
    have hle : -p * π.mean (vol .d3 R) - ξ * vol .d3 R (Finset.univ : Region .d3 L) ≤
        π.mean (fun I => surfaceZ Z aZ R μ I g ψ) +
        budget C C₀ C₂ R w b η ς ζ q O K hv hτ (simple f) := by
      subst l
      subst R
      have h := hj hg hp K D hk hK (outerCorners .d3 L q u r) (Finset.filter_subset _ _)
        ho.1 ho.2 (Recorded.pure ψ hψ.1 h1) (pure_mixture hh hψ h1)
      simp only [surfaceRecorded,Recorded.pure,Fin.sum_univ_one] at h
      exact h
    rw [hvol] at hle
    exact sub_le_iff_le_add.mpr (hle.trans (add_le_add le_rfl hfee))
  have hfee : 0 ≤ collarPayment .d3 ((q:ℝ)/R) w b a c (collarBoundary .d3 q O) F := by
    unfold collarPayment
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hF z))
  exact (sub_le_self _ hfee).trans (trivial_surface hq D hp hlq hZ hL ht _ _ _ hξ hR g ψ hmin O ho)

end Marginal.Reference

end FixedU
