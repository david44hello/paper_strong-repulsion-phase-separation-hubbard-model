-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.FromEndpoints
public import FixedU.GainFromPoint

@[expose] public section
namespace FixedU

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open SquareTJ.Large31

/-- The single input is a pointwise estimate on one planar mesh in one direction. -/
theorem from_directional (h : DirectionalFlux) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  from_endpoints (endpoints_of_directional h) d

end FixedU
