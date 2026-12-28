-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CellBase
public import FixedU.SnappedHot
public import FixedU.MeanComparison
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

def priceAfterCut (s : Side I τ P ι (Fin k)) (K : Cells d L R w)
    (O H : Region d L) (ς ζ η : ℝ) (q : ℕ) :=
  (∑ t ∈ H, ForcedFull.hotCubePrice s K q η 24 t) +
    ∑ t ∈ surfaceCubes d q O \ H, cubePrice s K q η ς ζ 24 t

lemma draw_small (D : DrawScales d L q l R w ς ζ η μ kc) :
    14*R ≤ (q:ℝ) ∧ 8*l ≤ q ∧ 10*w*R + 6*l ≤ (q:ℝ) ∧ ζ ≤ 1/100 ∧ 4*ζ+1/R ≤ 1 := by
  obtain ⟨hl,hlR,h40,_⟩ := D.geometry
  have hw := D.spin.hw
  have hr := zero_lt_one.trans_le D.spin.hR
  have hz := D.spin.hζ
  have hwr := mul_le_mul_of_nonneg_right hw hr.le
  have hs : ζ ≤ 1/100 := by nlinarith only [hz,hw,D.narrow]
  have ht : 5 ≤ R := (show (5:ℝ) ≤ l by exact_mod_cast hl).trans hlR
  have h1 : 1/R ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) ht
  exact ⟨by linarith,by exact_mod_cast (show 8*(l:ℝ) ≤ q by linarith),
    by linarith,hs,by linarith⟩

lemma hot_integral (D : DrawScales d L q l R w ς ζ η μ kc)
    (K K' : Cells d L R w) (s : Side I τ P ι (Fin k)) (r : Side B τ P' ι' (Fin j))
    (H : Region d L) (sep : Separated R w I B)
    (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₁ : SectorMixture s.wave) (h₂ : SectorMixture r.wave)
    (i : SpinGrid.Index w)
    (hint : Integrable (ForcedFull.allCost s K l q kc ς ζ η μ H i) (readMeasure I τ P ι)) :
    hotMean s r D.spin K K' (SpinGrid.spin_unit w i) sep q l H μ ≤
      ∫ ω, ForcedFull.allCost s K l q kc ς ζ η μ H i ω ∂readMeasure I τ P ι := by
  obtain ⟨hl,_,_,hlL,hRL,hwR,hwL⟩ := D.geometry
  let hu := SpinGrid.spin_unit w i
  have hg := SpinScales.gap_of_separated s r sep
  let C := D.spin.collar K K' s r hu hg
  obtain ⟨old,_,ho,_⟩ := (C.glue μ).lemma_13_1_mixture hτ h₁ h₂
  obtain ⟨new,hm⟩ := JointHotCut.modify C K q H μ 0 hτ h₁ h₂ ho
  obtain ⟨hf,_,hp,_⟩ := JointHotCut.marginal_hotPrice D.spin K K' s r hu hg
    (by omega : 1 ≤ l) hlL hb hb' q H 0 hτ h₂ (draw_small D).2.2.2.2 D.nonneg hRL hwR hwL sep hm
  exact integral_mono hf hint hp

omit [Fintype ι] [DecidableEq ι] in
lemma reference_mean (D : DrawScales d L q l R w ς ζ η μ kc)
    (K' : Cells d L R w) (s : Side I τ P ι (Fin k))
    (B' : ExteriorBoxes l B) (r : Side B τ B'.family ι' (Fin j))
    (sep : Separated R w I B) (hτ : 0 < τ) (hs : drawSurface R w q O B) :
    (SpinGrid.law w).mean (sideIntegral r K' I B ς μ η kc l) ≤
      sideBudget r K' O ς ζ η 24 q kc := by
  have hD : deepSites R w ζ B ⊆ layer I B := by
    rw [layer_comm]
    exact deep_layer (by linarith only [D.spin.hw] : 0 < w)
      (SpinScales.gap_of_separated s r sep).symm
  exact mean_integral_cost_le B' r K' D.spin D.cell hτ D.nonneg D.close D.narrow D.large
    D.small D.size D.divides D.geometry.2.2.1 D.lower D.upper hs.1 hs.2.1 hs.2.2 hD Finset.inter_subset_right

end Marginal

end FixedU
