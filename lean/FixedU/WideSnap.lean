-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideNear
public import FixedU.WideDraw
public import SquareTJ.WideHotEnergy2D
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Hot

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes WeakExchange.Crude
open WeakExchange.Geometry
open WeakExchange.JointHotCut (removed keep Output edge hops nearHops mass_eq pair_eq remainder
  hot_interior areaCost wallCost interiorBoundary)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardTexture (sq2)
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder


open FixedU FixedU.Marginal WeakExchange.CellSurface
open SquareTJ.WideStrip2D SquareTJ.WideStripZ SquareTJ.Wide.SingleNear
open WeakExchange.CrudeApply.Strip (nearConst)


/-- The estimate on one prescribed snapped surface with the physical
wide-window charge and a single complex input. -/
theorem snapped_draw (M : ℝ) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R μ : ℝ}, R₀ ≤ R → μ ≤ M →
    ∀ {q m l : ℕ} [NeZero m], 14 * R ≤ (q : ℝ) → 8 * l ≤ q → q ∣ L → 2 * q < L →
    ∀ (hp : CellParams L m l) (h2l : 2*l ≤ L) (S : Region .d2 L), S ⊆ corners .d2 L q →
    ∀ (v : Sites .d2 L), (∀ i, (v i).val < q) → ∀ (a : PartDraw .d2 L m l),
    let O := S.biUnion (cube q)
    let I := snappedBoundary m l O v a
    ∀ (hi : I.Nonempty) {f : CWave .d2 L} (hf : nsq f = 1),
    let D := exteriorBoxesOfPartDraw hp h2l a hi (snappedBoundary_cells hp h2l O v a)
    let s := singleSide hp h2l a hi (snappedBoundary_cells hp h2l O v a) hf
    ∀ {J : Region .d2 L} {w ς ζ η : ℝ} {kc : ℕ} {P' : Finset (Region .d2 L)}
      {ι' : Type} [Fintype ι'] [DecidableEq ι'] {j : ℕ} (r : Side J 1 P' ι' (Fin j))
      (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w) {u : Spinor} (hu : sq2 u = 1)
      (σ : Fin 2) (B : Sites .d2 L → ℝ) (F F' : Finset (Region .d2 L)),
      Separated R w I J → SectorMixture s.wave → SectorMixture r.wave →
      10*w*R + 6*l ≤ (q:ℝ) → ζ ≤ 1/100 →
      4 * ζ + 1 / R ≤ 1 → 0 ≤ μ → R ≤ L → 64 ≤ w * R → w * R ≤ 32 * L → Boxes l F → Boxes l F' →
      (F : Set (Region .d2 L)).PairwiseDisjoint id → (F' : Set (Region .d2 L)).PairwiseDisjoint id →
      let Q := fun z => crudeQ2DC ς ζ R kc a I (cube q z) f
      let H := hotCubes .d2 q R O Q B
      let E₀ := 2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z
      Integrable (hotCost s K l q kc ς ζ η μ u H F) (readMeasure I 1 ∅ ↥D.family) →
      ∀ {J₀ C₀ ε aZ m₀ p : ℝ} {Z : Perturbation .d2} {g : TJConf (V .d2 L) → ℝ},
      Z.Admissible J₀ C₀ ε → 2*Z.range < L → IsEvenTorusSize L → 0 < J₀ → 0 ≤ C₀ → 0 ≤ ε →
      IsLocalGauge (torusGraph 2 L) g → |aZ - exchangeDensity 2| ≤ ε →
      R = polaronR .d2 (4/J₀) → μ = shifted .d2 R m₀ C₀ → MinimumAt Z aZ R m₀ p g →
      ∀ (ψ : Recorded .d2 L 1) (φ : Recorded .d2 L j),
      s.wave = amplitudes g ψ.ψ → r.wave = amplitudes g φ.ψ →
      (-p) * vol .d2 R (Finset.univ : Region .d2 L) ≤
        surfaceRecorded Z aZ R m₀ I g ψ + surfaceRecorded Z aZ R m₀ J g φ +
        (areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) + R ^ 2 * E₀ +
          (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I 1 ∅ ↥D.family) +
          (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
            (r.mNonfull K' η) F' ω ∂readMeasure J 1 P' ι') +
          bulkError R μ I J + hotArea .d2 C₀ ε * ((q:ℝ)/R)^(Dim.d2.toNat-1) * H.card +
          areaPrice .d2 R C₀ I J + 2*ε * vol .d2 R (layer I J)) := by
  obtain ⟨R₀,_,hw⟩ := perturbed_draw M
  refine ⟨max 2 R₀,le_max_left _ _,?_⟩
  intro L _ R μ hR hcap q m l _ hq hl hd hL hp h2l S hS v hv a O I hi f hf D s
    J w ς ζ η kc P' ι' _ _ j r A K K' u hu σ B F F' sep h₁ h₂ hqR hz' hz hμ hRL hwR hwL
    hb hb' hF hF' Q H E₀ hint J₀ C₀ ε aZ m₀ p Z g hA hZL ht hj hc he hg ha hRJ hm hmin ψ φ hs hr
  have hq' : 0 < q := by have := hp.l_pos; omega
  let gap := SpinScales.gap_of_separated s r sep
  refine hw ((le_max_right _ _).trans hR) hcap hq hl hd hL hp S hS v a rfl s r A K K' hu gap σ
    Q B E₀ F F' sep zero_lt_one h₁ h₂ hz hμ hRL hwR hwL hb hb' hF hF' ?_ hint
    hA hZL ht hj hc he hg ha hRJ hm hmin ψ φ hs hr ?_
  · intro new hn
    exact SingleNear.collar_near_le hp h2l a v hi hf (collar A K K' s r hu gap) F F' K μ σ h₂
      hq' hd hL hqR hv ((le_max_left _ _).trans hR) A.hζ hz' hz
      (by linarith only [A.thick]) A.upper B hn
  · have h := JointHotCut.snapped_planes hq' hd hl (validCellParams_iff_cellParams.mpr hp) hS v a
    rw [GlueAverage.snapped_eq] at h
    exact h

end SquareTJ.Wide.Hot
