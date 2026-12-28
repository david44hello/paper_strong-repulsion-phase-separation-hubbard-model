-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideInputs
public import FixedU.PlainEmbed
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open WeakExchange WeakExchange.CellSurface WeakExchange.JointState WeakExchange.ReadingMatch
open WeakExchange.ReadingMatch.Plain SquareTJ SquareTJ.Statements2D
open SquareTJ.WideStripZ SquareTJ.NoReadLaw2D
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder Classical
namespace Marginal.WideCost
variable {L p l q : ℕ} [NeZero L] [NeZero p] {R w τ η θ : ℝ} {f : CWave .d2 L}
    {P : PartDraw .d2 L p l} {I : Region .d2 L}

open SquareTJ.Wide.SingleLocal

variable (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (I : Region .d2 L)

/-- Use precisely the cells of the random partition as spin labels. -/
def partition (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l) (I : Region .d2 L) : SpinMeasurementSetup.ReadCells .d2 L (CellIndex .d2 p) where
  cell := partCellOf P
  extCells := partExtCells P I
  P := Finset.univ.image (partCell P)
  tag := Function.invFun (partCell P)
  fiber := by
    intro D hd x
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    rw [Function.leftInverse_invFun (SquareTJ.WideStrip2D.partCell_injective hp hl P),eq_comm]
    exact (partCellOf_eq_iff hp hl P x j).symm

lemma tag_bijective : Function.Bijective
    (fun D : ↥(partition hp hl P I).P => (partition hp hl P I).tag D.1) := by
  have hi := Function.leftInverse_invFun (SquareTJ.WideStrip2D.partCell_injective hp hl P)
  constructor
  · rintro ⟨D,hD⟩ ⟨U,hU⟩ h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hU
    change Function.invFun (partCell P) (partCell P i) = Function.invFun (partCell P) (partCell P j) at h
    rw [hi i,hi j] at h
    subst j
    rfl
  · intro i
    exact ⟨⟨partCell P i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,hi i⟩

lemma ext_region (h : ∀ j, partCell P j ⊆ I ∨ partCell P j ⊆ Iᶜ) :
    (partition hp hl P I).extRegion = Iᶜ := by
  ext x
  simp only [SpinMeasurementSetup.ReadCells.extRegion,partition,partExtCells,
    Finset.mem_filter,Finset.mem_univ,true_and]
  have hx := mem_partCell_partCellOf hp hl P x
  exact ⟨fun he => he hx,fun hc => (h _).resolve_left (fun he => (Finset.mem_compl.mp hc) (he hx))⟩

lemma ext_family (hi : I.Nonempty) (h : ∀ j, partCell P j ⊆ I ∨ partCell P j ⊆ Iᶜ) :
    (SquareTJ.WideStrip2D.exteriorBoxesOfPartDraw hp hl P hi h).family =
      (partition hp hl P I).P.filter fun D => (partition hp hl P I).tag D ∈ (partition hp hl P I).extCells := by
  have ht := Function.leftInverse_invFun (SquareTJ.WideStrip2D.partCell_injective hp hl P)
  change (partExtCells P I).image (partCell P) =
    (Finset.univ.image (partCell P)).filter fun D => Function.invFun (partCell P) D ∈ partExtCells P I
  ext D
  rw [Finset.mem_filter]
  constructor
  · intro hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,by rwa [ht j]⟩
  · rintro ⟨hd,hh⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    rw [ht j] at hh
    exact Finset.mem_image.mpr ⟨j,hh,rfl⟩

def spinOnly (f : CWave .d2 L) :=
  (plain (partition hp hl P I)).setup (by norm_num : (0:ℝ)<1) (coordAmp (singleLift f))

lemma full_amp (f : CWave .d2 L) (σ : (spinOnly hp hl P I f).FullLabel) :
    (spinOnly hp hl P I f).fullAmp σ = fun _ => partLabelAmp P f σ.2 := by
  let A := plain (partition hp hl P I)
  let M := spinOnly hp hl P I f
  funext i
  have hpost : M.postRead σ.1 i = coordAmp (singleLift f) i := by
    have h := A.postRead_eq (by norm_num : (0:ℝ)<1) (coordAmp (singleLift f)) σ.1 i
    exact congrArg (WithLp.toLp 2) (h.trans
      (Reading.readWave_empty .d2 1 ((A.windowEquiv 1) σ.1) (coordAmp (singleLift f) i).ofLp))
  change fullHoleAmp M.cell σ.2 (M.postRead σ.1 i) = _
  rw [hpost]
  rfl

lemma full_weight (f : CWave .d2 L) (σ : (spinOnly hp hl P I f).FullLabel) :
    (spinOnly hp hl P I f).fullWeight σ = partSpinLabelWeight P f σ.2 := by
  rw [SpinMeasurementSetup.fullWeight,full_amp,holeWeight]
  change (∑ _ : Fin 1, partSpinLabelWeight P f σ.2) = _
  rw [Fin.sum_univ_one]

end Marginal.WideCost

end FixedU
