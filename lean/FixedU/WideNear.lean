-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Single complex physical input on the wide window, adapted from the planar strip estimates.
module

public import FixedU.WideLocal
public import SquareTJ.WideNearCollar2D
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.SingleNear
open SquareTJ.Wide.Near

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes WeakExchange.Crude
open WeakExchange.JointHotCut (removed keep Output edge hops nearHops hops_int edge_integral)
open WeakExchange.CrudeApply.Strip (nearConst nearConst_nn)
open WeakExchange.CellSurface (CellParams PartDraw CellIndex partCell)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.WideStrip2D SquareTJ.WideStripZ
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

section Cold
variable {L : ℕ} [NeZero L] {R w ς ζ τ : ℝ} {kc q : ℕ} {I J O : Region .d2 L}
    {P P' : Finset (Region .d2 L)} {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
    {s : Side I τ P ι κ} {r : Side J τ P' ι' κ'}

section SingleWave

variable {p l : ℕ} [NeZero p] (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P₁ : PartDraw .d2 L p l)
  (hI_ne : I.Nonempty) (hI_cells : ∀ D : CellIndex .d2 p, partCell P₁ D ⊆ I ∨ partCell P₁ D ⊆ Iᶜ)
  {f : CWave .d2 L} (hf : nsq f = 1)

/-- The case of a single complex wave without readings. The first side may carry any measured cutoffs `N`, as
the left side of a collar does, because the local price does not see them. The hot cubes are chosen
with the crude price of the realization. -/
theorem wide_near_le_crude {r : Side J 1 P' ι' κ'} (w' ς' ζ' : ℝ) (u : Spinor)
    (N : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P₁ hI_ne hI_cells).family → Region .d2 L)
    (hN : ∀ z, MeasurableSet {ω | z ∈ N ω})
    {K₀ H₀ : Type} [Fintype H₀]
    (G : WideGluing R w ς ζ kc
      (sideWideWithCutoffs (singleSide hp h2l P₁ hI_ne hI_cells hf) R w' ς' ζ' u N hN) r K₀ H₀)
    (σ : Fin 2) (hs : SectorMixture r.wave)
    (hq : 0 < q) (hd : q ∣ L) (hR : 2 ≤ R) (hz : 0 < ζ) (hz' : ζ ≤ 1 / 100)
    (hzR : 4 * ζ + 1 / R ≤ 1) (hzL : 1 ≤ 5 * ζ * R) (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (hloc : ∀ z ∈ corners .d2 L q,
      ((cube q z) ∩ thicken .d2 (10 * w * R) (rim .d2 I ∪ rim .d2 Iᶜ)).Nonempty →
        z ∈ surfaceCubes .d2 q O)
    (K : Cells .d2 L R w) (B : Sites .d2 L → ℝ) {new : Output .d2 L}
    (hnew : Resolves (Gluing.productMeasure I J 1 ∅ P'
        ↥(exteriorBoxesOfPartDraw hp h2l P₁ hI_ne hI_cells).family ι')
      (Hot.trial G (hotBoundary .d2 R q I (hotCubes .d2 q R O
        (fun z => crudeQ2DC ς ζ R kc P₁ I (cube q z) f) B)) σ) new) :
    nearHops R ζ I new + hops (boundary .d2 L I) new ≤
      2 * nearConst .d2 *
        ∑ z ∈ coldCubes .d2 q R O (fun z => crudeQ2DC ς ζ R kc P₁ I (cube q z) f) B,
          crudeQ2DC ς ζ R kc P₁ I (cube q z) f :=
  wide_near_le G σ zero_lt_one hs hq hd hR hz hz' hzR hzL hac hloc K
    (fun z => crudeQ2DC ς ζ R kc P₁ I (cube q z) f) B
    (fun z _ => (single_local_le_crude hp h2l P₁ hI_ne hI_cells hf G.hς G.small ζ R kc (cube q z)).1)
    (fun z _ => (single_local_le_crude hp h2l P₁ hI_ne hI_cells hf G.hς G.small ζ R kc (cube q z)).2)
    hnew

end SingleWave

end Cold

open WeakExchange.CellSurface
variable {L : ℕ} [NeZero L] {R w ς ζ : ℝ} {kc q p l : ℕ} [NeZero p] {J O : Region .d2 L}
    {P' : Finset (Region .d2 L)} {ι' κ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype κ']

variable (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P₁ : PartDraw .d2 L p l) (v : Sites .d2 L)
  (hI_ne : (snappedBoundary p l O v P₁).Nonempty) {f : CWave .d2 L} (hf : nsq f = 1)

/-- **Strip and surface bonds of the hot collar** at one draw of the surface: both energies of the
modified state are at most `2 * nearConst .d2` times the crude prices of the cold cubes. -/
theorem collar_near_le {r : Side J 1 P' ι' κ'}
    (C : WideCollarData R w ς ζ kc
      (singleSide hp h2l P₁ hI_ne (snappedBoundary_cells hp h2l O v P₁) hf) r)
    (F F' : Finset (Region .d2 L)) (K : Cells .d2 L R w) (μ : ℝ) (σ : Fin 2)
    (hs : SectorMixture r.wave) (hq : 0 < q) (hd : q ∣ L) (hL : 2 * q < L)
    (hql : 10 * w * R + 6 * l ≤ (q : ℝ)) (hv : ∀ i, (v i).val < q)
    (hR : 2 ≤ R) (hz : 0 < ζ) (hz' : ζ ≤ 1 / 100) (hzR : 4 * ζ + 1 / R ≤ 1)
    (hzL : 1 ≤ 5 * ζ * R) (hac : ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R)
    (B : Sites .d2 L → ℝ) {new : Output .d2 L} :
    let I := snappedBoundary p l O v P₁
    let Q := fun z => crudeQ2DC ς ζ R kc P₁ I (cube q z) f
    Hot.Modification C F F' K q (hotCubes .d2 q R O Q B) μ σ new →
    nearHops R ζ I new + hops (boundary .d2 L I) new ≤
      2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z := by
  intro I Q hm
  exact wide_near_le_crude hp h2l P₁ hI_ne (snappedBoundary_cells hp h2l O v P₁) hf w ς ζ C.u
    (Hot.forced C K q (hotCubes .d2 q R O Q B)).N (Hot.forced C K q (hotCubes .d2 q R O Q B)).hN
    (Hot.glue (Hot.forced C K q (hotCubes .d2 q R O Q B)) F F' μ) σ hs hq hd hR hz hz' hzR hzL hac
    (snapped_localization hp hq hL hql O v hv P₁) K B hm.resolves

end SquareTJ.Wide.SingleNear
