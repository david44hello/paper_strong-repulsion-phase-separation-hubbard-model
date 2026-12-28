-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HotDraw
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


set_option maxHeartbeats 2300000 in
/-- The perturbed counterpart of the snapped interior estimate, including
the first-side boundary hopping charge and the second-side reference cost. -/
theorem snapped_hot (d : Dim) (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R w J m C₀ ε p aZ : ℝ}, R₀ ≤ R →
    ∀ (Z : Perturbation d), Z.Admissible J C₀ ε → 2*Z.range < L →
      IsEvenTorusSize L → 0 < J → 0 ≤ C₀ → 0 ≤ ε →
    ∀ (g : TJConf (V d L) → ℝ), IsLocalGauge (torusGraph d.toNat L) g →
      |aZ - exchangeDensity d.toNat| ≤ ε → R = polaronR d (4/J) →
      MinimumAt Z aZ R m p g →
    let μ := shifted d R m C₀
    0 ≤ μ → μ ≤ M →
    ∀ {q b l : ℕ}, 14*R ≤ (q:ℝ) → 8*l ≤ q → q ∣ L → 2*q < L → ValidCellParams L b l →
    ∀ (D : Region d L), D ⊆ corners d L q →
    ∀ (v : Sites d L), (∀ i, (v i).val < q) →
    ∀ (a : PartSample d.toNat L b l),
    let O := D.biUnion (cube q)
    let I := snappedSurface b l O v a
    ∀ {B : Region d L} {τ ς ζ η : ℝ} {kc k j : ℕ} {P P' : Finset (Region d L)}
      {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      (ψ : Recorded d L k) (φ : Recorded d L j)
      (s : Side I τ P ι (Fin k)) (r : Side B τ P' ι' (Fin j))
      (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
      {u : Spinor} (hu : sq2 u = 1) (sep : Separated R w I B),
      s.wave = amplitudes g ψ.ψ → r.wave = amplitudes g φ.ψ →
      0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      10*w*R + 6*l ≤ (q:ℝ) → ζ ≤ 1/100 → 4*ζ+1/R ≤ 1 →
      R ≤ L → 64 ≤ w*R → w*R ≤ 32*L → Boxes l P → Boxes l P' →
      let Q := qCube s R ζ ς kc q
      let Y := badCharge s K η q
      let H := HotCubes.hotCubes d q R O Q Y
      let cold := coldCubes d q R O Q Y
      (-p) * vol d R (Finset.univ : Region d L) ≤
        surfaceRecorded Z aZ R m I g ψ + surfaceRecorded Z aZ R m B g φ +
        ((JointHotCut.areaCost d M + hotArea d C₀ ε) * ((q:ℝ)/R)^(d.toNat-1) * H.card +
          R^2 * (2 * nearConst d * ∑ z ∈ cold, Q z) +
          hotMean s r A K K' hu sep q l H μ + sideMean r I B K' u ς η μ kc l +
          bulkError R μ I B + areaPrice d R C₀ I B + 2*ε * vol d R (layer I B)) := by
  obtain ⟨R₀,hr₀,hcut⟩ := JointHotCut.lemma_14_2_interior_boundary d M
  refine ⟨R₀,hr₀,?_⟩
  intro L _ R w J m C₀ ε p aZ hR Z hA hL ht hj hc he g hg ha hR' hmin μ hμ hm
    q b l h14 hl hd h2 hp D hD v hv a O I B τ ς ζ η kc k j P P' ι ι' _ _ _ _
    ψ φ s r A K K' u hu sep hf hf' hτ h₁ h₂ hcol hz hzR hRL hwR hwL hb hb' Q Y H cold
  have hq : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have gap₀ := SpinScales.gap_of_separated s r sep
  obtain ⟨old,new,_,_,_,hmod,_,_,_,_,_,_,_,hi⟩ :=
    hcut hR hm h14 hl hd h2 hp D hD v hv a s r A K K' hu gap₀ 0 hτ h₁ h₂ hcol hz
  let C := JointHotCut.areaCost d M * ((q:ℝ)/R)^(d.toNat-1) * H.card
  let T := R^2 * (2 * nearConst d * ∑ z ∈ cold, Q z)
  have hi' : JointHotCut.interiorBoundary R μ ζ I new ≤ surfaceEnergy d R μ I s.wave + (C+T) := by
    rw [← add_assoc]
    exact hi
  have h := hot_draw hA hL ht hj hc he hg ha hR' hmin ψ φ A K K' s r hf hf' hu hp.l_pos
    (by omega) hb hb' hτ h₂ hμ hRL hwR hwL sep hzR q hq h2 h14
    (JointHotCut.snapped_planes hq hd hl hp hD v a) H 0 (C+T) old new hmod hi'
  refine h.trans_eq ?_
  unfold C T μ
  ring

end Marginal

end FixedU
