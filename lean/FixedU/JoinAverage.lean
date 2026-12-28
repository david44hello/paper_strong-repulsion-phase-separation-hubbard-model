-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.DrawEstimate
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
variable {u : V d L → Occupation d L → ℝ}

lemma move_holes (t : V d L) (η : TJConf (V d L)) :
    (holes (Spin.moveCfg (d := d) t η)).card = (holes η).card := by
  have he : holes (Spin.moveCfg (d := d) t η) = (holes η).map (Equiv.addLeft t).toEmbedding := by
    ext z
    obtain ⟨x,rfl⟩ := (Equiv.addLeft t).surjective z
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_holes,mem_holes,
      Spin.add_left_app (d := d),Spin.move_apply]
  rw [he,Finset.card_map]

lemma shifted_sectors (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (φ : Recorded d L j)
    (hφ : SectorMixture (amplitudes g φ.ψ)) (t : V d L) :
    SectorMixture (amplitudes g (φ.shift hu t).ψ) := by
  intro i
  obtain ⟨a,ha⟩ := hφ i
  refine ⟨a,fun η hn => ?_⟩
  have h : LocalGauge.gauged g (φ.ψ i) (Spin.moveCfg (d := d) t η) = 0 :=
    ha _ (by rw [move_holes];exact hn)
  change LocalGauge.gauged g (Spin.pull (Spin.shiftO (d := d) t) (u t) (φ.ψ i)) η = 0
  rw [Spin.move_gauged hg,h,mul_zero]

def meanCharge (hq : 2 ≤ q) (hp : CellParams L b l) (K K' : Cells d L R w)
    (O : Region d L) (C₀ ε ς ζ η τ : ℝ) (hg : ∀ η, g η * g η = 1)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (ψ : Recorded d L k) (φ : Recorded d L j)
    (hn : ∀ z : Draw d L q b l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) :=
  (draws d L hq b l).mean fun z =>
    (Outside.unifSiteLaw d L).mean fun t =>
      drawCharge hp K K' O C₀ ε ς ζ η τ hg ψ (φ.shift hu t) z (hn z).1 (hn z).2

set_option maxHeartbeats 1200000 in
/-- Uniform two-sided comparison before replacing the expectation of
the two measurable prices by the exterior statistics. -/
theorem join_average (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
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
    ∀ (D : DrawScales d L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R))
      (K K' : Cells d L R w) (hq : 2 ≤ q) (hp : CellParams L b l)
      (S : Region d L) (hS : S ⊆ corners d L q),
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq b l O
    ∀ (ho : O.Nonempty) (ho' : (Oᶜ).Nonempty) (ψ : Recorded d L k) (φ : Recorded d L j),
    0 < τ → SectorMixture (amplitudes g ψ.ψ) → SectorMixture (amplitudes g φ.ψ) →
    ∀ {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
      {M δ' : ℝ}, 0 ≤ M → 0 ≤ δ' → seaBulkDefect d L R μ + 2*ε + p ≤ M →
    let Λ := (Finset.univ : Region d L)
    surfaceRecorded Z aZ R m Λ g φ ≤ (-p+δ') * vol d R Λ →
    -p * ρ.mean (vol d R) - δ' * vol d R Λ ≤
      ρ.mean (fun I => surfaceRecorded Z aZ R m I g ψ) +
      meanCharge hq hp K K' O C₀ ε ς ζ η τ hg.sq_one hu ψ φ (D.nonempty hp hS ho ho') +
      (totalBoundary d C₀ ε / R + M * shellCoeff d * w) * area q R O := by
  obtain ⟨a,δ,b₀,ha,hδ,hb₀,h⟩ := draw_estimate d hw hς hs hζ hζw
  refine ⟨a,δ,b₀,ha,hδ,hb₀,?_⟩
  intro L q b l k j _ R J m C₀ ε p aZ η τ hR hη Z hA hL ht hj hc he g hg haZ hr hmin μ
    hμ D K K' hq hp S hS O ρ ho ho' ψ φ hτ h₁ h₂ u hu M δ' hM hδ' hcap Λ hφ
  have hn := D.nonempty hp hS ho ho'
  let E (z : Draw d L q b l) (t : V d L) :=
    drawCharge hp K K' O C₀ ε ς ζ η τ hg.sq_one ψ (φ.shift hu t) z (hn z).1 (hn z).2
  refine mean_comparison hA hL ht hj hc he hg hu hr hq hp D.divides D.size D.spin.hR
    (by linarith only [hw]) D.geometry.2.1 D.scale hS ψ φ E hM hδ' hcap hφ ?_
  intro z hz I B
  have point (t : V d L) := h hR hη Z hA hL ht hj hc he hg haZ hr hmin hμ
    D K K' hq hp S hS ψ (φ.shift hu t) hτ h₁ (shifted_sectors hg hu φ h₂ t) z hz (hn z).1 (hn z).2
  exact ⟨(point 0).1,fun t => (point t).2⟩

end Marginal

end FixedU
