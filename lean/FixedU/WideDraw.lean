-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ModifiedBound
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


open FixedU FixedU.Marginal

/-- The price in dimension two for a prescribed draw of the surface.
The measured inputs are complex Fock vectors with arbitrary auxiliary records. -/
theorem perturbed_draw (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R μ : ℝ}, R₀ ≤ R → μ ≤ M →
    ∀ {q m l : ℕ}, 14 * R ≤ (q : ℝ) → 8 * l ≤ q → q ∣ L → 2 * q < L → CellSurface.CellParams L m l →
    ∀ (S : Region .d2 L), S ⊆ corners .d2 L q →
    ∀ (v : Sites .d2 L) (a : CellSurface.PartDraw .d2 L m l),
    let O := S.biUnion (cube q)
    ∀ {I J : Region .d2 L}, I = CellSurface.snappedBoundary m l O v a →
    ∀ {τ w ς ζ η : ℝ} {kc : ℕ} {P P' : Finset (Region .d2 L)}
      {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      {k j : ℕ} (s : Side I τ P ι (Fin k)) (r : Side J τ P' ι' (Fin j))
      (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w) {u : Spinor} (hu : sq2 u = 1)
      (gap : Wide R (2 * w) I J) (σ : Fin 2) (Q B : Sites .d2 L → ℝ) (E₀ : ℝ)
      (F F' : Finset (Region .d2 L)),
      Separated R w I J → 0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      4 * ζ + 1 / R ≤ 1 → 0 ≤ μ → R ≤ L → 64 ≤ w * R → w * R ≤ 32 * L → Boxes l F → Boxes l F' →
      (F : Set (Region .d2 L)).PairwiseDisjoint id → (F' : Set (Region .d2 L)).PairwiseDisjoint id →
      let H := hotCubes .d2 q R O Q B
      (∀ new : Output .d2 L, Modification (collar A K K' s r hu gap) F F' K q H μ σ new →
        nearHops R ζ I new + hops (boundary .d2 L I) new ≤ E₀) →
      Integrable (hotCost s K l q kc ς ζ η μ u H F) (readMeasure I τ P ι) →
      ∀ {J₀ C₀ ε aZ m₀ p : ℝ} {Z : Perturbation .d2} {g : TJConf (V .d2 L) → ℝ},
      Z.Admissible J₀ C₀ ε → 2*Z.range < L → IsEvenTorusSize L → 0 < J₀ → 0 ≤ C₀ → 0 ≤ ε →
      IsLocalGauge (torusGraph 2 L) g → |aZ - exchangeDensity 2| ≤ ε →
      R = polaronR .d2 (4/J₀) → μ = shifted .d2 R m₀ C₀ → MinimumAt Z aZ R m₀ p g →
      ∀ (ψ : Recorded .d2 L k) (φ : Recorded .d2 L j),
      s.wave = amplitudes g ψ.ψ → r.wave = amplitudes g φ.ψ →
      (∀ z : Sites .d2 L, ∀ i, ((planes .d2 I (cube q z) i).card:ℝ) ≤ 4*(Dim.d2.toNat:ℝ)) →
      (-p) * vol .d2 R (Finset.univ : Region .d2 L) ≤
        surfaceRecorded Z aZ R m₀ I g ψ + surfaceRecorded Z aZ R m₀ J g φ +
        (areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) + R ^ 2 * E₀ +
          (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι) +
          (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
            (r.mNonfull K' η) F' ω ∂readMeasure J τ P' ι') +
          bulkError R μ I J + hotArea .d2 C₀ ε * ((q:ℝ)/R)^(Dim.d2.toNat-1) * H.card +
          areaPrice .d2 R C₀ I J + 2*ε * vol .d2 R (layer I J)) := by
  obtain ⟨R₀,hR₀,hw⟩ := wide_modified_energy M
  refine ⟨R₀,hR₀,?_⟩
  intro L _ R μ hR hcap q m l hq hl hd hL hp S hS v a O I J hI τ w ς ζ η kc P P' ι ι'
    _ _ _ _ k j s r A K K' u hu gap σ Q B E₀ F F' sep hτ h₁ h₂ hz hμ hRL hwR hwL hb hb' hF hF'
    H hnear hint J₀ C₀ ε aZ m₀ p Z g hA hZL ht hj hc he hg ha hRJ hm hmin ψ φ hf hf' hpl
  obtain ⟨new,_,hn,hmod,henergy⟩ := hw hR hcap hq hl hd hL hp S hS v a hI s r A K K' hu gap σ Q B E₀
    F F' sep hτ h₁ h₂ hz hμ hRL hwR hwL hb hb' hF hF' hnear hint
  have hfirst := hmod.first
  change complexReduced I new = complexReduced I
    (removeHolesEuclidean (stdSign _) σ (thetaS .d2 R (hotBoundary .d2 R q I H) I) s.wave) at hfirst
  have hsecond := hmod.second
  rw [hf] at hfirst henergy
  rw [hf'] at hsecond henergy
  have hq' : 1 ≤ q := by have := hp.l_pos; omega
  let E := areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) + R ^ 2 * E₀ +
    (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι) +
    (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
      (r.mNonfull K' η) F' ω ∂readMeasure J τ P' ι') + bulkError R μ I J
  refine modified_bound hA hZL ht hj hc he hg ha hRJ hmin ψ φ A.hR (by linarith only [A.hw])
    sep q hq' hL hq hpl H σ E new hn hfirst hsecond ?_
  rw [← hm]
  unfold E
  linarith only [henergy]

end SquareTJ.Wide.Hot
