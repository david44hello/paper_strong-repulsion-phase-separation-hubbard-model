-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.FromDirectional
public import FixedU.GainRowJoin

@[expose] public section
namespace FixedU

open HubbardCoexistence HubbardFerro HubbardSurface WeakExchange
open SquareTJ.Large31

/-- Two remaining inputs concern the zero mean and the wall remainder on planar rows. -/
theorem from_rows (h₃ : RowZeroEstimate) (h₅ : RowRemEstimate) (d : Dim) :
    EnergyLaw d ∧ SpaceLaw d ∧ StableLaw d :=
  from_directional (directional_of_two h₃ h₅) d

end FixedU
