-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CrudeGradMain
public import FixedU.CrudeGradEnergy

/-!
# Lemma 5.3 from the energies of the labels, and the axioms (`CrudeGradAx`)
-/

@[expose] public section
namespace SquareTJ.CrudeGrad

/-- **Lemma 5.3 (`GradBound`)** from the energies of the labels of one draw. -/
theorem gradBound_of_energy (h : EnergyBound) : Crude55.GradBound :=
  gradBound_of_long (longBound_of_energy h)

end SquareTJ.CrudeGrad
