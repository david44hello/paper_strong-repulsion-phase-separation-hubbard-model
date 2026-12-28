-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideComparison
public import FixedU.PlanarSigns
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.SingleLocal
open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.WideStripZ
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open FixedU FixedU.Marginal FixedU.Marginal.Square GlueAverage GluePrice

def charges {L p l q : ℕ} [NeZero L] [NeZero p] {R w : ℝ}
    (hq : 2 ≤ q) (K : Cells .d2 L R w) (O : Region .d2 L)
    (kc : ℕ) (ς ζ θ a c b : ℝ) (f g : CWave .d2 L) :=
  (draws .d2 L hq p l).mean fun z =>
    (Outside.unifSiteLaw .d2 L).mean fun t =>
      firstCharge p l q kc K ς ζ θ a c b z.1.2 O (left O z) f +
      secondCharge p l q kc K ς ζ θ c b z.2 O (right (gap R w) O z) (translateWaveC t g)

/-- Before estimating the mean of each charge, the translation average gives the
same energy inequality for every fixed-sector pair. -/
def AverageComparison (C₀ c₀ : ℝ) : Prop :=
  ∀ ς : ℝ, 0 < ς → ς ≤ 1 / 4 →
  ∃ a c w₀ : ℝ, 0 ≤ a ∧ 1 ≤ c ∧ 24 ≤ w₀ ∧
  ∀ w : ℝ, w₀ ≤ w →
  ∃ θ b δμ : ℝ, 0 < θ ∧ 2 * θ < rhoStarConst .d2 ∧ 0 ≤ b ∧ 0 < δμ ∧
  ∀ S : ℝ, 0 < S →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R
    let ζ := c₀ / w
    ∀ (q kc : ℕ) (hq : 2 ≤ q), 1000 * w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R → 2 ^ kc ∣ q →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    2*q < L → 1 ≤ R → (l:ℝ) ≤ R →
    10*w*R ≤ (gap R w:ℝ) → (gap R w:ℝ) ≤ 11*w*R →
    8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3 →
    ∀ S_O : Region .d2 L, S_O ⊆ corners .d2 L q →
    ∀ μ : ℝ, |μ - kappaConst .d2| ≤ δμ →
    let O := S_O.biUnion (cube q)
    (∀ z : Draw .d2 L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) →
    ∀ {J₀ ε aZ m₀ p₀ M δ : ℝ} {Z : Perturbation .d2} {v : TJConf (V .d2 L) → ℝ},
      Z.Admissible J₀ C₀ ε → 2*Z.range < L → 0 < J₀ → 0 ≤ ε → ε ≤ 1 →
      IsLocalGauge (torusGraph 2 L) v → |aZ - exchangeDensity 2| ≤ ε →
      R = polaronR .d2 (4/J₀) → μ = shifted .d2 R m₀ C₀ → MinimumAt Z aZ R m₀ p₀ v →
      0 ≤ M → 0 ≤ δ → seaBulkDefect .d2 L R μ + 2*ε + p₀ ≤ M →
      ∀ h ≤ torusSites .d2 L, ∀ k ≤ torusSites .d2 L, ∀ ψ φ : Vec .d2 L,
      ψ ∈ sectorP .d2 L h → φ ∈ sectorP .d2 L k → ‖ψ‖ = 1 → ‖φ‖ = 1 →
      let Λ := (Finset.univ : Region .d2 L)
      let π := Exterior.law hq p l O
      surfaceZ Z aZ R m₀ Λ v φ ≤ (-p₀+δ)*vol .d2 R Λ →
      -p₀ * π.mean (vol .d2 R) - δ * vol .d2 R Λ ≤
        π.mean (fun I => surfaceZ Z aZ R m₀ I v ψ) +
        charges (p := p) (l := l) hq K O kc ς ζ θ a c b (LocalGauge.gauged v ψ) (LocalGauge.gauged v φ) +
        (totalBoundary .d2 C₀ ε / R + M * shellCoeff .d2 * w) * area q R O

theorem average {C₀ c₀ : ℝ} (hc : 0 ≤ C₀) (h₀ : 0 < c₀) (h₁ : c₀ ≤ 1 / 100) :
    AverageComparison C₀ c₀ := by
  intro ς hς hς4
  obtain ⟨a,c,w₀,ha,hc',hw₀,hmain⟩ := local_join_of_cells hc h₀ h₁ Cell.cellPrices2D ς hς hς4
  refine ⟨a,c,w₀,ha,hc',hw₀,?_⟩
  intro w hw
  obtain ⟨θ,b,d,hθ,hθ',hb,hd,h⟩ := hmain w hw
  refine ⟨θ,b,d,hθ,hθ',hb,hd,?_⟩
  intro S hs
  filter_upwards [h S hs] with R hR
  intro l ζ q kc hq hqlo hqhi hlo hhi hkq
  filter_upwards [hR q kc hq hqlo hqhi hlo hhi hkq] with L hL
  intro _ ht hqL K hk hk0 p _ hp h2q hr hl hg1 hg2 hwide S₀ hS μ hμ O hnon
    J₀ ε aZ m₀ p₀ M δ Z v hZ hZL hj he he1 hv haz hRJ hm hmin hM hδ hcap
    i hi j hj' ψ φ hψ hφ h1 h2 Λ π href
  choose u hu htq using exact_signs ht hj' hφ hv
  let X := Recorded.pure ψ hψ.1 h1
  let Y := Recorded.pure φ hφ.1 h2
  let f := LocalGauge.gauged v ψ
  let g := LocalGauge.gauged v φ
  let E := fun (z : Draw .d2 L q p l) (t : V .d2 L) =>
    firstCharge p l q kc K ς ζ θ a c b z.1.2 O (left O z) f +
    secondCharge p l q kc K ς ζ θ c b z.2 O (right (gap R w) O z) (translateWaveC t g)
  have hpos := zero_lt_one.trans_le hr
  have hw4 : 4 ≤ w := by linarith only [hw₀,hw]
  have hlen : (Z.range:ℝ) ≤ R := by
    rw [hRJ]
    exact hZ.1.trans (Real.sqrt_le_iff.mpr ⟨hRJ ▸ hpos.le,by rw [← hRJ]; nlinarith only [hr]⟩)
  have hh : surfaceRecorded Z aZ R m₀ Λ v Y ≤ (-p₀+δ)*vol .d2 R Λ := by
    simpa only [surfaceRecorded,Y,Recorded.pure,Fin.sum_univ_one] using href
  have hcmp := mean_comparison hZ hZL ht hj hc he hv hu hRJ hq hp hqL h2q hr hw4 hl hqlo
    hS X Y E hM hδ hcap hh
  suffices -p₀ * π.mean (vol .d2 R) - δ * vol .d2 R Λ ≤
      π.mean (fun I => surfaceRecorded Z aZ R m₀ I v X) +
      (draws .d2 L hq p l).mean (fun z => (Outside.unifSiteLaw .d2 L).mean (E z)) +
      (totalBoundary .d2 C₀ ε / R + M * shellCoeff .d2 * w) * area q R O by
    simpa only [surfaceRecorded,X,Recorded.pure,Fin.sum_univ_one,charges,E,f,g] using this
  apply hcmp
  intro z _ I J
  have hsep := separated hp hpos hwide (hnon z).1 (hnon z).2
  refine ⟨gap_of_separated hlen hpos (by linarith only [hw4]) (by omega : 1<L) hsep,?_⟩
  intro t
  have heI : I = snappedBoundary p l O (shiftSite z.1.1) z.1.2 := snapped_eq O _ _
  have heJ : J = snappedBoundary p l (Geometry.outerSet (gap R w) O) (shiftSite z.1.1) z.2 :=
    snapped_eq _ _ _
  have han : nsq f = 1 := (LocalGauge.nsq_gauged (g := v) hv.sq_one hψ.1).trans (by rw [h1,one_pow])
  have hbn : nsq (translateWaveC t g) = 1 := (nsq_translateWaveC t g).trans
    ((LocalGauge.nsq_gauged (g := v) hv.sq_one hφ.1).trans (by rw [h2,one_pow]))
  have hY : singleLift (translateWaveC t g) = amplitudes v (Y.shift hu t).ψ := by
    change singleLift (translateWaveC t g) =
      singleLift (LocalGauge.gauged v (Spin.pull (Spin.shiftO (d := .d2) t) (u t) φ))
    rw [htq]
  have hX : singleLift f = amplitudes v X.ψ := rfl
  have hsm := pure_mixture (g := v) hi hψ h1
  have hsm' := shifted_sectors (d := .d2) hv hu Y (pure_mixture (g := v) hj' hφ h2) t
  rw [← hY] at hsm'
  have hcost := hL ht hqL K hk hk0 p hp (gap R w) hg1 hg2 S₀ hS μ hμ f (translateWaveC t g)
    han hbn z.1.1 z.1.2 z.2 (heI ▸ (hnon z).1) (heJ ▸ (hnon z).2) hsm hsm'
    hZ hZL hj he he1 hv haz hRJ hm hmin X (Y.shift hu t) hX hY
  unfold E
  change _ ≤ surfaceRecorded Z aZ R m₀ I v X + surfaceRecorded Z aZ R m₀ J v (Y.shift hu t) +
    (firstCharge p l q kc K ς ζ θ a c b z.1.2 O I f + secondCharge p l q kc K ς ζ θ c b z.2 O J (translateWaveC t g) +
      areaPrice .d2 R C₀ I J + (seaBulkDefect .d2 L R μ + 2*ε) * vol .d2 R (layer I J))
  rw [heI,heJ]
  refine hcost.trans_eq ?_
  unfold bulkError vol
  ring

end SquareTJ.Wide.SingleLocal
