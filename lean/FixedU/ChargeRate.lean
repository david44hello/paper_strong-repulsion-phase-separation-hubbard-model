-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CubicBound
public import FixedU.SmoothEmpty
public import FixedU.ComplexOne
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage FullCharge Absorb
namespace Marginal.Reference
open RefCells
variable {L q r l m M : ℕ} [NeZero L] {R w b J C C₀ C₂ ς ζ η τ : ℝ}
  {u : Sites .d3 L → Kind} {f : CWave .d3 L}

def simple (f : CWave .d3 L) : TJConf (Sites .d3 L) → EuclideanSpace ℂ (Fin 1) :=
  fun x => WithLp.toLp 2 (fun _ => f x)

def firstConstant (C C₀ C₂ ς : ℝ) :=
  max 24 (max (Cube.coldRate .d3 * Cube.emptyRate .d3)
    (max (Cube.areaRate (Cube.hotRate .d3 C₀) (Cube.coldRate .d3) ς C₂ +
      2 + stripRate ς C + totalAreaFactor .d3 24) (RefCells.emptyRate .d3 24)))

def badConstant (C₀ ς ζ w η : ℝ) :=
  max 1 (Cube.defectRate (Cube.hotRate .d3 C₀) (Cube.coldRate .d3)
    (totalBadFactor .d3 w ς ζ 24) ς w η)

def boundaryLoss (C ς w b : ℝ) :=
  1/w + stripRate ς C / w + areaCharge .d3 w b

lemma per_area (hw : 0 < w) (hb : 0 ≤ b) (C C₀ C₂ ς : ℝ) :
    let A := firstConstant C C₀ C₂ ς
    Cube.areaRate (Cube.hotRate .d3 C₀) (Cube.coldRate .d3) ς C₂ / w +
      boundaryLoss C ς w b ≤ A/w + A*(16*b) := by
  intro A
  have ha : 24 ≤ A := le_max_left _ _
  have hmax : max (Cube.areaRate (Cube.hotRate .d3 C₀) (Cube.coldRate .d3) ς C₂ +
      2 + stripRate ς C + totalAreaFactor .d3 24) (RefCells.emptyRate .d3 24) ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h1 := div_le_div_of_nonneg_right ((le_max_left _ _).trans hmax) hw.le
  have h2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hmax) hb
  unfold boundaryLoss areaCharge
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith only [h1,h2,mul_nonneg (show 0 ≤ A by linarith only [ha]) hb]

lemma on_collar (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (hw : 0 < w) (hR : 0 < R) (hq : 21*w*R ≤ (q:ℝ))
    (hr : 10 ≤ r) (hrM : r+10 ≤ M) (hf : D.complexAllowed J b M u f)
    {z : Sites .d3 L} (hz : z ∈ collarBoundary .d3 q (outerRegion .d3 L q u r)) :
    Flex.complexBeta hp hτ q K η f z = Flex.avgBeta hp K q τ η u f z := by
  rw [Flex.jitter_beta hp hτ q K η u f z (Flex.collar_contains D K hw hR hq hr hrM hf hz)]
  unfold Flex.avgBeta
  rw [Flex.flat_mean]

lemma surplus_le (D : Grid .d3 L q) (hu : nsq f = 1) (C₂ R : ℝ)
    {z : Sites .d3 L} (hz : z ∈ corners .d3 L q) :
    Cube.surplus R C₂ q (simple f) z ≤
      max 0 (fiveEnergy .d3 R q f z - C₂*((q:ℝ)/R)^Dim.d3.toNat * nsq f) := by
  unfold Cube.surplus fiveEnergy
  rw [← kinetic_register,Fin.sum_univ_one,hu,mul_one,max_comm]
  exact max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left
    (Crude.kinetic_mono (enlarged_subset_fiveCube D.positive D.divides hz) f) (sq_nonneg R)) le_rfl)

end Marginal.Reference

end FixedU
