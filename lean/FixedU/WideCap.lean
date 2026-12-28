-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideInputs
public import FixedU.ShellMeans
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

open ReadingMatch HotCubes MeasureTheory SquareTJ.WideStrip2D
open scoped Classical

def cap := activeCellsConst .d2 * 10

lemma cap_pos : 0 < cap := mul_pos (activeCellsConst_pos _) (by norm_num)

/-- At most a constant times the side length is needed even for an
atypical draw. Only the first region uses the cap. -/
lemma empty_cap (hq : 2 ≤ q) (hw : 1 ≤ w) (hr : 2 ≤ R)
    (hL : 2*q < L) (h6 : 6*w*R ≤ q)
    (hs : SurfaceLaw .d2 R w 10 q O (Exterior.law hq p l O))
    (x : Placement L q p l) (hx : 0 < (section8JointLaw2D hq p l).weight x) :
    empty K θ O Q f x ≤ cap * ((q:ℝ)/R) := by
  let I := snap O x
  have hi : 0 < (Exterior.law hq p l O).weight I :=
    (Law.weight_map_pos_iff (section8JointLaw2D hq p l) (snap O) I).mpr ⟨x,hx,rfl⟩
  have ht := card_activeCells_cube_le (by omega : 1 ≤ q) (by omega) hL hr hw h6 K
    (hs.1 I hi).2.2.1 Q
  have hw' := zero_lt_one.trans_le hw
  let H := cap * ((q:ℝ)/R)
  have hH : 0 ≤ H := mul_nonneg cap_pos.le (div_nonneg (Nat.cast_nonneg _) (by linarith))
  unfold empty drawEmpty
  split
  · rename_i h
    let r := drawSide x.2 I f h
    let ν := readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 x.2 h.2.2.1 h.2.2.2.1).family
    have hv (a : Pair .d2 L) : emptySample K θ q I a Q ≤ H := by
      unfold emptySample
      have sub := (Finset.filter_subset (fun y => a.eEmpty θ Iᶜ (K.large y))
        (cubeEmptyShellCells K q I Q)).trans (cubeEmptyShellCells_subset_cubeActiveCells hw K q I Q)
      have hd := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card sub)).trans ht
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
      change w^1 * (cap * (((q:ℝ)/R)/w)^1) = cap * ((q:ℝ)/R)
      rw [pow_one,pow_one,mul_left_comm,mul_div_cancel₀ _ hw'.ne']
    change (∫ ω, r.mass ω * emptySample K θ q I (r.pair ω) Q ∂ν) ≤ H
    obtain ⟨hin,hunit⟩ := r.normal one_pos
    refine (integral_mono_of_nonneg
      (Eventually.of_forall fun ω => mul_nonneg (nsqSide_nonneg (r.f ω))
        (emptySample_nonneg hw'.le K θ q I (r.pair ω) Q)) (hin.mul_const H)
      (Eventually.of_forall fun ω => mul_le_mul_of_nonneg_left (hv (r.pair ω))
        (nsqSide_nonneg (r.f ω)))).trans_eq ?_
    rw [integral_mul_const,hunit,one_mul]
  · exact hH

end Marginal.WideCost

end FixedU
