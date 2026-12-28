-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideFirst
public import FixedU.WideSecond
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

open Geometry

lemma mean_draw (hq : 2 ≤ q) (A B : Placement L q p l → ℝ) :
    (draws .d2 L hq p l).mean (fun z => A z.1 + B (z.1.1,z.2)) =
      (section8JointLaw2D hq p l).mean A + (section8JointLaw2D hq p l).mean B := by
  rw [Law.mean_add,draws]
  have he : section8JointLaw2D (L := L) hq p l =
      (shiftLaw (quarticIsBoundedShiftLaw Dim.d2.toNat hq)).withUniform
        (PartSample Dim.d2.toNat L p l) := rfl
  rw [he]
  have hn : (Fintype.card (PartSample Dim.d2.toNat L p l):ℝ) ≠ 0 := by positivity
  simp only [Law.mean_withUniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn]

theorem split_charges (hq : 2 ≤ q) :
    let π := section8JointLaw2D hq p l (L := L)
    let ρ := Outside.unifSiteLaw .d2 L
    let O' := outerSet (gap R w) O
    charges (p := p) (l := l) hq K O kc ς ζ θ a c b f g =
      (∑ Q ∈ surfaceCubes .d2 q O, π.mean (hot q p l kc K ς ζ θ a c b O Q f)) +
      ∑ Q ∈ surfaceCubes .d2 q O, ρ.mean fun t =>
        π.mean (cold q p l kc K ς ζ θ c b O' Q (translateWaveC t g)) := by
  intro π ρ O'
  let X := surfaceCubes .d2 q O
  let A := fun x => ∑ Q ∈ X, hot q p l kc K ς ζ θ a c b O Q f x
  let B := fun x => ρ.mean fun t => ∑ Q ∈ X, cold q p l kc K ς ζ θ c b O' Q (translateWaveC t g) x
  have he (z : Draw .d2 L q p l) :
      ρ.mean (fun t => SquareTJ.Wide.SingleLocal.firstCharge p l q kc K ς ζ θ a c b z.1.2 O (left O z) f +
        SquareTJ.Wide.SingleLocal.secondCharge p l q kc K ς ζ θ c b z.2 O (right (gap R w) O z) (translateWaveC t g)) =
        A z.1 + B (z.1.1,z.2) := by
    rw [Law.mean_add,Law.mean_const]
    have hl : left O z = snap O z.1 := snapped_eq ..
    have hr : right (gap R w) O z = snap O' (z.1.1,z.2) := snapped_eq ..
    rw [hl,hr]
    rfl
  refine (congrArg (draws .d2 L hq p l).mean (funext he)).trans ((mean_draw hq A B).trans ?_)
  refine congrArg₂ (· + ·) (Law.mean_sum π X (fun Q => hot q p l kc K ς ζ θ a c b O Q f)) ?_
  let F := fun Q t => cold q p l kc K ς ζ θ c b O' Q (translateWaveC t g)
  refine (Law.means_commute π ρ (fun x t => ∑ Q ∈ X, F Q t x)).trans ?_
  refine Eq.trans ?_ (Law.mean_sum ρ X (fun Q t => π.mean (F Q t)))
  exact congrArg ρ.mean (funext fun t => Law.mean_sum π X (fun Q => F Q t))

end Marginal.WideCost

end FixedU
