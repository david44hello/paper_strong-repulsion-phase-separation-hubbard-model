-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CrudeMain
public import FixedU.CrudeGradAx
public import FixedU.CrudeSinglet
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open SquareTJ SquareTJ.Statements2D

/-- A single-draw energy estimate and the physical large-cell comparison
suffice for all conclusions in both dimensions. -/
theorem from_local_energy (hbody : PositiveGain alphaMin2D)
    (hlocal : CrudeGrad.EnergyBound) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  fixed_repulsion hbody (CrudeGrad.gradBound_of_energy hlocal) CrudeSinglet.singletBound d

end FixedU
