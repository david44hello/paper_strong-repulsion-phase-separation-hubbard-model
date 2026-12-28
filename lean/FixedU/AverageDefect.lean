-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReferenceMotion
public import FixedU.RefDensity
public import FixedU.FlexMatchBeta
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

/-- A bound on the charge in the full torus for every rectangular mesh
gives the same bound per volume on every window after translation. -/
theorem averaged_defect (ht : IsEvenTorusSize L) (hh : h ≤ torusSites .d3 L)
    (hp : ψ ∈ sectorP .d3 L h) (hn : ‖ψ‖ = 1)
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (hτ : 0 < τ) (hv : ValidCellParams L m l)
    (H : ∀ [Flex.Mesh], ∀ t, Flex.bad l K τ η (motion g u ψ t) Finset.univ ≤
      ξ * vol .d3 R (Finset.univ : Region .d3 L))
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    badFraction hv hτ q K η (ensemble g hu (Recorded.pure ψ hp.1 hn)) a ≤ ξ := by
  let V := vol .d3 R (enlarged .d3 L q a)
  let ν := Outside.unifSiteLaw .d3 L
  let A := PartSample Dim.d3.toNat L m l
  let F (ω : A) (t : Sites .d3 L) :=
    let _ := Flex.jitterMesh hv ω
    Flex.bad l K τ η (motion g u ψ t) (enlarged .d3 L q a) / V
  have hdiv (f : Sites .d3 L → ℝ) : ν.mean (fun t => f t / V) = ν.mean f / V := by
    simp only [Law.mean, Finset.sum_div, mul_div_assoc]
  have h₁ (ω : A) : ν.mean (F ω) ≤ ξ := by
    let _ := Flex.jitterMesh hv ω
    unfold F
    rw [hdiv]
    exact Flex.local_mean D K hL hk hK hR (motion g u ψ)
      (fun t r => Classical.choice (motion_covariant ht hh hp hg hu t r)) H ha
  have he (t : Sites .d3 L) :
      Flex.complexBeta hv hτ q K η (motion g u ψ t) a / V =
        (Fintype.card A:ℝ)⁻¹ * ∑ ω, F ω t := by
    rw [Flex.jitter_beta hv hτ q K η (fun _ => .unread) _ _
      (fun x _ => by rw [Defect.zone D.positive]; exact Finset.subset_univ _)]
    simp only [Flex.betaMean,Defect.zone D.positive]
    rw [div_eq_inv_mul _ (Fintype.card A:ℝ),mul_div_assoc,Finset.sum_div]
    rfl
  change ν.mean (fun t => Flex.complexBeta hv hτ q K η (motion g u ψ t) a / V) ≤ ξ
  simp_rw [he]
  rw [Law.mean_scale, Law.mean_sum _ _ F]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h₁ ω)
    (by positivity : 0 ≤ (Fintype.card A:ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end Marginal.RefCells

end FixedU
