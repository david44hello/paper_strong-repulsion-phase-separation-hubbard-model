-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CrudeDomains
public import FixedU.Crude55Final
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open SquareTJ.Wide.SingleLocal SquareTJ.PlanarZ
namespace Marginal.WideCost

variable {L p p₁ q l l₁ kc : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f g : CWave .d2 L} {Q : Sites .d2 L}

open SquareTJ.Crude55
/-- The hypotheses below involve only the kinetic estimates on the square lattice.
The parameters also work at the endpoint α = 0.466. -/
theorem from_three {α c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100)
    (hα : alphaMin2D ≤ α) (hα' : α < alphaMax2D)
    (hbody : PositiveGain α) (hgrad : GradBound) (hsing : SingletBound)
    (d : Dim) : EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d := by
  have hmax : α < 1/(Real.pi-1) := by
    have hl : α < 0.875 / 1.875 := by simpa [alphaMax2D,HubbardPlane.alpha2] using hα'
    have hp : 0 < Real.pi-1 := by linarith [Real.pi_gt_three]
    refine hl.trans ?_
    rw [div_lt_div_iff₀ (by norm_num) hp]
    linarith only [Real.pi_lt_d4]
  exact all_from_strips h0 h1 hα hα' hbody
    (strips hmax h0 h1 (prop_5_5_physical_of_grad_singlets_and_theorem_3_1 hgrad hsing hbody)) d

end Marginal.WideCost

open SquareTJ.Crude55
/-- The three main results in both dimensions at a fixed choice of the two
auxiliary constants. Each input is an unperturbed planar estimate. -/
theorem fixed_repulsion
    (hbody : PositiveGain alphaMin2D)
    (hgrad : GradBound) (hsing : SingletBound) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  Marginal.WideCost.from_three (c₀ := 1/100) (by norm_num) le_rfl le_rfl
    (by norm_num [alphaMax2D,alphaMin2D,HubbardPlane.alpha2]) hbody hgrad hsing d

end FixedU
