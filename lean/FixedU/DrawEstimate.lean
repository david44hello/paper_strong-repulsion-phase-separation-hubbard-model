-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SelectDirection
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open HubbardTexture (sq2)
open WeakExchange.Geometry

variable {d : Dim} {L k j l : ℕ} [NeZero L] {J C₀ ε p aZ m : ℝ}
  {Z : Perturbation d} {g : TJConf (V d L) → ℝ}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B W : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ]


open FullCharge GlueAverage CellSurface
variable {q b : ℕ} {μ : ℝ} {O : Region d L}

open GluePrice

def firstCharge (s : Side I τ P ι (Fin k)) (K : Cells d L R w)
    (O : Region d L) (C₀ ε ς ζ η : ℝ) (q kc : ℕ) :=
  let Q := qCube s R ζ ς kc q
  let Y := badCharge s K η q
  let H := HotCubes.hotCubes d q R O Q Y
  let cold := coldCubes d q R O Q Y
  (JointHotCut.areaCost d (kappaConst d+1) + hotArea d C₀ ε) * ((q:ℝ)/R)^(d.toNat-1) * H.card +
    R^2 * (2 * nearConst d * ∑ z ∈ cold, Q z) + priceAfterCut s K O H ς ζ η q

def drawCharge (hp : CellParams L b l) (K K' : Cells d L R w) (O : Region d L)
    (C₀ ε ς ζ η τ : ℝ) (hg : ∀ η, g η * g η = 1) (ψ : Recorded d L k)
    (φ : Recorded d L j) (z : Draw d L q b l)
    (hi : (left O z).Nonempty) (hb : (right (gap R w) O z).Nonempty) :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let v : Sites d L := shiftToSite z.1.1
  let A := ExteriorBoxes.snapped hv O v z.1.2 hi
  let A' := ExteriorBoxes.snapped hv (outerSet (gap R w) O) v z.2 hb
  let s := A.side τ (amplitudes_unit hg ψ)
  let r := A'.side τ (amplitudes_unit hg φ)
  let kc := Crude.dyadicCutoff ς ζ R
  firstCharge s K O C₀ ε ς ζ η q kc + sideBudget r K' O ς ζ η 24 q kc

lemma cost_sum {X Y M P F G D B E : ℝ}
    (h : X ≤ Y + (M + F + G + D + B + E))
    (hp : F + G ≤ P) : X ≤ Y + (M + P + B + (D + E)) := by
  linarith only [h,hp]

set_option maxHeartbeats 2500000 in
/-- Fixed-draw comparison for complex states of either lattice dimension,
with all direction choices and all measurements paid for at that draw. -/
theorem draw_estimate (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
    ∀ {L q b l k j : ℕ} [NeZero L] {R J m C₀ ε p aZ η τ : ℝ},
      R₀ ≤ R → η ≤ η₀ →
    ∀ (Z : Perturbation d), Z.Admissible J C₀ ε → 2*Z.range < L →
      IsEvenTorusSize L → 0 < J → 0 ≤ C₀ → 0 ≤ ε →
    ∀ {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g),
      |aZ - exchangeDensity d.toNat| ≤ ε → R = polaronR d (4/J) → MinimumAt Z aZ R m p g →
    let μ := shifted d R m C₀
    |μ-kappaConst d| ≤ δ →
    ∀ (_D : DrawScales d L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R))
      (K K' : Cells d L R w) (hq : 2 ≤ q) (hp : CellParams L b l)
      (S : Region d L), S ⊆ corners d L q →
    let O := S.biUnion (cube q)
    ∀ (ψ : Recorded d L k) (φ : Recorded d L j),
    0 < τ → SectorMixture (amplitudes g ψ.ψ) → SectorMixture (amplitudes g φ.ψ) →
    ∀ (z : Draw d L q b l), 0 < (draws d L hq b l).weight z →
    let I := left O z
    let B := right (gap R w) O z
    ∀ hi : I.Nonempty, ∀ hb : B.Nonempty,
    Gap (d := d) Z.range I B ∧
    -p * vol d R (Finset.univ : Region d L) ≤
      surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ +
      (drawCharge hp K K' O C₀ ε ς ζ η τ hg.sq_one ψ φ z hi hb + areaPrice d R C₀ I B +
        (seaBulkDefect d L R μ + 2*ε) * vol d R (layer I B)) := by
  obtain ⟨a,ha,hhot⟩ := snapped_hot d (kappaConst d+1)
  obtain ⟨e,δ,b₀,he,hδ,hb,hselect⟩ := select_direction d hw hς hs hζ hζw
  refine ⟨e,δ,max a b₀,he,hδ,hb.trans (le_max_right _ _),?_⟩
  intro L q b l k j _ R J m C₀ ε p aZ η τ hR hη Z hA hL ht hj hc he' g hg haZ hr hmin μ
    hμ D K K' hq hp S hS O ψ φ hτ h₁ h₂ z hz I B hi hB
  obtain ⟨h14,h8,h10,ht',hthin⟩ := draw_small D
  obtain ⟨hl,hlR,_,_,hRL,hwR,hwL⟩ := D.geometry
  have hv := validCellParams_iff_cellParams.mpr hp
  have hr0 := zero_lt_one.trans_le D.spin.hR
  let v : Sites d L := shiftToSite z.1.1
  have hvq (i) : (v i).val < q := by
    unfold v shiftToSite
    rw [ZMod.val_natCast_of_lt ((z.1.1 i).isLt.trans_le (Nat.le_of_dvd (NeZero.pos L) D.divides))]
    exact (z.1.1 i).isLt
  have sep : Separated R w I B := GlueAverage.separated hp hr0 D.gap_le hi hB
  have hr' : (Z.range:ℝ) ≤ R := by
    have h := hA.1
    rw [← hr] at h
    exact h.trans (Real.sqrt_le_iff.mpr ⟨hr0.le,by nlinarith [D.spin.hR]⟩)
  refine ⟨gap_of_separated hr' hr0 (by linarith) (by omega) sep,?_⟩
  let A := ExteriorBoxes.snapped hv O v z.1.2 hi
  let A' := ExteriorBoxes.snapped hv (outerSet (gap R w) O) v z.2 hB
  let s := A.side τ (amplitudes_unit hg.sq_one ψ)
  let r := A'.side τ (amplitudes_unit hg.sq_one φ)
  let kc := Crude.dyadicCutoff ς ζ R
  let Q := qCube s R ζ ς kc q
  let Y := badCharge s K η q
  let H := HotCubes.hotCubes d q R O Q Y
  obtain ⟨hi',hb'⟩ := draw_surfaces hq hp D.divides D.spin.hR (by linarith only [hw])
    hlR D.scale hS z hz
  obtain ⟨i,hiCost⟩ := hselect ((le_max_right _ _).trans hR) hη hμ D K K' A A' s r H sep
    (hotCubes_subset_surfaceCubes ..) hi' hb' hτ h₁ h₂
  have hcap : μ ≤ kappaConst d + 1 := by linarith only [(abs_le.mp D.close).2]
  have h := hhot ((le_max_left _ _).trans hR) Z hA hL ht hj hc he' g hg haZ hr hmin
    D.nonneg hcap h14 h8 D.divides D.size hv S hS v hvq z.1.2 ψ φ s r D.spin K K'
    (SpinGrid.spin_unit w i) sep rfl rfl hτ h₁ h₂ h10 ht' hthin hRL hwR hwL A.boxes A'.boxes
  refine (cost_sum h hiCost).trans_eq ?_
  have herr (Y W : Region d L) (x : ℝ) :
      bulkError R x Y W = seaBulkDefect d L R x * vol d R (layer Y W) := by
    rw [bulkError,vol,mul_div_assoc]
  rw [herr,add_mul (seaBulkDefect d L R μ),← add_assoc _ (priceAfterCut s K O H ς ζ η q)]
  rfl

end Marginal

end FixedU
