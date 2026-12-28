-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.GainEndpoints
public import FixedU.FromGain

@[expose] public section
namespace FixedU

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open SquareTJ.Large31

/-- Conditional on the four endpoint estimates for the planar lattice. -/
theorem from_endpoints (h : EndpointBound) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  from_gain (gain_of_internal (internal_of_endpoints h)) d

end FixedU
