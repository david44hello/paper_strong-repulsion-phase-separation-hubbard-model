-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlanarSurface
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState WeakExchange.CellSurface
open MeasureTheory SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
namespace Marginal.WideCost

theorem signs {L p p₁ l l₁ q : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w : ℝ} (K : Cells .d2 L R w) (W : Window) (τ η C₂ : ℝ)
    (f g : CWave .d2 L) :
    0 ≤ nuEmpty2DC p l q K τ η g ∧
    0 ≤ nuBad2DC p l q K τ η g ∧ 0 ≤ nuD2DC p₁ l₁ q W R g ∧
    (∀ Q, 0 ≤ vEmptyNoRead2DC p l q K τ η Finset.univ f Q) ∧
    (∀ Q, 0 ≤ gamma2D_physC p p₁ l l₁ q W K τ η C₂ Finset.univ f Q) := by
  have he (Y : Region .d2 L) (j : CWave .d2 L) :
      0 ≤ partSingleMean2DC p l j (fun P ω => Outside.untruncEmptyVolume K (2*η)
        (partNoReadRegion τ P Finset.univ ω) (partRawPair P j ω) Y) := by
    unfold partSingleMean2DC
    refine Law.mean_nonneg _ fun P => integral_nonneg fun ω =>
      mul_nonneg (partSpinLabelWeight_nonneg P j ω) ?_
    unfold Outside.untruncEmptyVolume
    refine Finset.sum_nonneg fun _ _ => ?_
    split
    · unfold vol; exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg R)
    · exact le_rfl
  have hb (j : CWave .d2 L) :
      0 ≤ partSingleMean2DC p l j (fun P ω => Outside.untruncBadCharge K (2*η)
        (partNoReadRegion τ P Finset.univ ω) (partRawPair P j ω) (cube q 0)) := by
    unfold partSingleMean2DC
    refine Law.mean_nonneg _ fun P => integral_nonneg fun ω =>
      mul_nonneg (partSpinLabelWeight_nonneg P j ω) ?_
    unfold Outside.untruncBadCharge
    refine Finset.sum_nonneg fun _ _ => ?_
    split
    · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
    · exact le_rfl
  refine ⟨Law.mean_nonneg _ (fun _ => div_nonneg (he _ _) (sq_nonneg _)),
    Law.mean_nonneg _ (fun _ => div_nonneg (hb _) (sq_nonneg _)),
    Law.mean_nonneg _ (fun _ => div_nonneg (le_max_left _ _) (sq_nonneg _)),fun _ => he _ _,?_⟩
  intro Q
  exact add_nonneg (add_nonneg (SquareTJ.PlanarZ.betaNoRead2DC_nonneg ..) (le_max_left _ _)) (le_max_left _ _)
end Marginal.WideCost

end FixedU
