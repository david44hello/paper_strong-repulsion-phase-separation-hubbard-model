-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SidePrices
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

/-- Uniform choice of spin after the two exterior measurements.
The same output direction controls the costs on both sides. -/
theorem select_direction (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
    ∀ {L q l k j : ℕ} [NeZero L] {R η μ τ : ℝ},
      R₀ ≤ R → η ≤ η₀ → |μ-kappaConst d| ≤ δ →
      let kc := Crude.dyadicCutoff ς ζ R
      ∀ (D : DrawScales d L q l R w ς ζ η μ kc)
        (K K' : Cells d L R w) {I B O : Region d L}
        {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
        (A : ExteriorBoxes l I) (A' : ExteriorBoxes l B)
        (s : Side I τ A.family ι (Fin k)) (r : Side B τ A'.family ι' (Fin j))
        (H : Region d L) (sep : Separated R w I B),
      H ⊆ surfaceCubes d q O → drawSurface R w q O I → drawSurface R w q O B →
      0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      ∃ i : SpinGrid.Index w,
        hotMean s r D.spin K K' (SpinGrid.spin_unit w i) sep q l H μ +
          sideMean r I B K' (SpinGrid.spin w i) ς η μ kc l ≤
          priceAfterCut s K O H ς ζ η q + sideBudget r K' O ς ζ η 24 q kc := by
  obtain ⟨e,b,a,he,hb,ha,h⟩ := ForcedFull.all_estimate d hw hς hs hζ hζw
  refine ⟨e,b,a,he,hb,ha,?_⟩
  intro L q l k j _ R η μ τ hR hη hμ kc D K K' I B O ι ι' _ _ _ _ A A' s r H sep hH hi hj hτ h₁ h₂
  have hd : 2^Crude.dyadicCutoff ς ζ R ∣ L := D.spin.divides
  obtain ⟨hint,_,_,hupper⟩ := (h hR hη hμ D.size D.geometry.2.2.1 D.lower D.upper
    hd A s K O H hi.1 hi.2.1 hi.2.2 hH).2 hτ
  let F (i : SpinGrid.Index w) :=
    hotMean s r D.spin K K' (SpinGrid.spin_unit w i) sep q l H μ
  let G := sideIntegral r K' I B ς μ η kc l
  have hf : (SpinGrid.law w).mean F ≤ priceAfterCut s K O H ς ζ η q := by
    refine le_trans ?_ hupper
    exact Law.mean_le _ fun i _ => hot_integral D K K' s r H sep A.boxes A'.boxes hτ h₁ h₂ i (hint i)
  have hg : (SpinGrid.law w).mean G ≤ sideBudget r K' O ς ζ η 24 q kc :=
    reference_mean D K' s A' r sep hτ hj
  obtain ⟨i,hi'⟩ := GlueAverage.choose_spin w (fun i => (F i,G i))
  exact ⟨i,hi'.trans (add_le_add hf hg)⟩

end Marginal

end FixedU
