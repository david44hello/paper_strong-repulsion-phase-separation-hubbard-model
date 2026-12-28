-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlainPoint
public import FixedU.ShellMeans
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

variable (K : Cells .d2 L R w) (τ η : ℝ)
  (P : PartDraw .d2 L p l) (f : CWave .d2 L)

lemma raw_measurable (Ω : Region .d2 L) : MeasurablePairFamily (partRawPair P f) (fun _ => Ω) := by
  refine ⟨fun x i => measurable_partLabelSpinor P x i,?_,?_⟩
  · intro i j
    have he (ω) : (partRawPair P f ω).Γ i j = partRawDensityMatrix P f ω i j :=
      congrArg (fun t : Kernel .d2 L => t i j) (partRawPair_Γ P f ω)
    simp_rw [he]
    exact measurable_partRawDensityMatrix P f i j
  · intro x
    by_cases h : x ∈ Ω <;> simp [h]

lemma bad_nn (z : Sites .d2 L) : 0 ≤ badAt K τ η P f z := by
  refine integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P f ω) ?_
  dsimp only
  split
  · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
  · exact le_rfl

lemma empty_nn (z : Sites .d2 L) : 0 ≤ emptyAt K τ η P f z := by
  refine integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P f ω) ?_
  dsimp only
  split <;> norm_num

lemma sum_bad (Y : Region .d2 L) :
    (∑ z ∈ K.inside Y, badAt K τ η P f z) =
      fullCellMean P f τ (fun r Ω => Outside.untruncBadCharge K η Ω r Y) := by
  unfold badAt fullCellMean
  simp_rw [untruncBadCharge_eq_rawBadCharge]
  unfold Cells.rawBadCharge
  simp_rw [Finset.mul_sum]
  symm
  refine integral_finsetSum _ fun z _ => ?_
  refine integrable_part_by_region τ P Finset.univ
    (fun Ω ω => partSpinLabelWeight P f ω *
      (if (partRawPair P f ω).badAt Ω R η (K.large z) then
        1 + (partRawPair P f ω).localTrace (K.large z) else 0)) fun Ω => ?_
  have h := raw_measurable P f Ω
  refine integrable_part_weighted_bounded P f
    (Measurable.ite (h.measurableSet_badAt R η (K.large z))
      (measurable_const.add (h.measurable_localTrace (K.large z))) measurable_const)
    (M := 1+((K.large z).card:ℝ)) fun ω => ?_
  split
  · rw [abs_of_nonneg (add_nonneg zero_le_one (Pair.localTrace_nonneg ..))]
    exact add_le_add le_rfl (Pair.localTrace_le_card ..)
  · rw [abs_zero]; positivity

lemma sum_empty (Y : Region .d2 L) :
    (∑ z ∈ K.inside Y, vol .d2 R (K.box z) * emptyAt K τ η P f z) =
      fullCellMean P f τ (fun r Ω => Outside.untruncEmptyVolume K η Ω r Y) := by
  unfold emptyAt fullCellMean
  simp_rw [untruncEmptyVolume_eq_rawEmptyVolume]
  unfold Cells.rawEmptyVolume
  simp_rw [Finset.mul_sum]
  symm
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    split_ifs <;> ring
  · intro z _
    refine integrable_part_by_region τ P Finset.univ
      (fun Ω ω => partSpinLabelWeight P f ω *
        (if (partRawPair P f ω).emptyAt Ω R η (K.large z) then vol .d2 R (K.box z) else 0)) fun Ω => ?_
    have h := raw_measurable P f Ω
    refine integrable_part_weighted_bounded P f
      (Measurable.ite (h.measurableSet_emptyAt R η (K.large z)) measurable_const measurable_const)
      (M := |vol .d2 R (K.box z)|) fun ω => ?_
    split
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _

lemma empty_scaled (hr : 0 < R) (hw : 0 ≤ w) (Y : Region .d2 L) :
    w^2 * (∑ z ∈ K.inside Y, emptyAt K τ η P f z) ≤
      8^2 * fullCellMean P f τ (fun r Ω => Outside.untruncEmptyVolume K η Ω r Y) := by
  rw [← sum_empty,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (w_pow_le_eight_pow_mul_vol_box hr hw K z) (empty_nn ..)

end Marginal.WideCost

end FixedU
