-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideDyadic
public import FixedU.PlainMeans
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

/-- The fixed-sector perturbed joining estimate from the two near-surface
bounds alone. No assumptions about the perturbation enter those bounds. -/
theorem join_from_strips {α c₀ C₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100)
    (hc : 0 ≤ C₀) (hsurf : TwoStrips α c₀) : DyadicJoin C₀ α c₀ :=
  join h0 h1 hc hsurf labelEstimate

theorem all_from_strips {α c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100)
    (hα : alphaMin2D ≤ α) (hα' : α < alphaMax2D)
    (hbody : PositiveGain α) (hsurf : TwoStrips α c₀) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  all_from_square_estimates h0 h1 hα hα' hbody hsurf labelEstimate d

end Marginal.WideCost

end FixedU
