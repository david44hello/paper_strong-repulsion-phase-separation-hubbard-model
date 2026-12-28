-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.MeshMain
public import FixedU.SquareKinetic
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open SquareTJ SquareTJ.Statements2D

/-- The only input here is the unperturbed comparison for large planar cells.
The cubic conclusions also have unconditional proofs in CubicMain. -/
theorem from_gain (comparison : PositiveGain alphaMin2D) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  fixed_repulsion comparison CrudeGrad.gradient CrudeSinglet.singletBound d

end FixedU
