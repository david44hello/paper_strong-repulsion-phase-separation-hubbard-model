-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlainSetup
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open WeakExchange WeakExchange.CellSurface WeakExchange.JointState WeakExchange.ReadingMatch
open WeakExchange.ReadingMatch.Plain SquareTJ SquareTJ.Statements2D
open SquareTJ.WideStripZ SquareTJ.NoReadLaw2D
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder Classical
namespace Marginal.WideCost
variable {L p l q : ℕ} [NeZero L] [NeZero p] {R w τ η θ : ℝ} {f : CWave .d2 L}
    {P : PartDraw .d2 L p l} {I : Region .d2 L}

variable (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : CWave .d2 L)

/-- The two normalizations agree even when the outcome has zero weight. -/
lemma norm_raw (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    normHoleGamma (d := .d2) (stdSign _) Finset.univ (partLabelSpinor P ω)
      (fun _ : Fin 1 => partLabelAmp P f ω) = partRawDensityMatrix P f ω := by
  have he : holeWeight (fun _ : Fin 1 => partLabelAmp P f ω) = partSpinLabelWeight P f ω := by
    rw [holeWeight,Fin.sum_univ_one]; rfl
  rw [normHoleGamma,he]
  by_cases h : partSpinLabelWeight P f ω = 0
  · ext i j
    simp [h,partRawDensityMatrix,partNormOneHoleAmp]
  rw [ite_eq_right h]
  ext i j
  have hs : ((partSpinLabelWeight P f ω)⁻¹ : ℝ) =
      (1 / Real.sqrt (partSpinLabelWeight P f ω)) * (1 / Real.sqrt (partSpinLabelWeight P f ω)) := by
    rw [one_div,← mul_inv, Real.mul_self_sqrt (partSpinLabelWeight_nonneg P f ω)]
  simp only [Matrix.smul_apply,smul_eq_mul,unnormHoleGamma,Matrix.of_apply,Finset.mem_univ,
    and_self,ite_true,Fin.sum_univ_one,partRawDensityMatrix,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [partNormOneHoleAmp,ite_eq_right h,star_mul',RCLike.star_def,
    Complex.conj_ofReal,hs,Complex.ofReal_mul]
  ring!

lemma full_gamma (σ : (spinOnly hp hl P I f).FullLabel) :
    ((spinOnly hp hl P I f).fullPair σ).Γ = (partRawPair P f σ.2).Γ := by
  rw [SpinMeasurementSetup.fullPair,pauliPair_Γ,full_amp]
  exact (norm_raw P f σ.2).trans (partRawPair_Γ P f σ.2).symm

end Marginal.WideCost

end FixedU
