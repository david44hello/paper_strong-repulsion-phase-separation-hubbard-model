-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.TranslatedLow
public import FixedU.FlexRefScale
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
open WeakExchange.Geometry CellSurface GlueAverage
namespace Marginal.RefCells
variable {L h q m l : ℕ} [NeZero L] {R w τ η ξ J b C₀ ε aZ μ δ : ℝ}
  {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ} {ψ : Vec .d3 L}
  {Z : Perturbation .d3}

/-- A small energy per volume on the full torus controls the translated
reference fraction for any interface. No dependence on its area enters
the threshold. -/
theorem small_surface (ht : IsEvenTorusSize L) (hh : h ≤ torusSites .d3 L)
    (hp : ψ ∈ sectorP .d3 L h) (hn : ‖ψ‖ = 1)
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (hj : 0 < J) (hr : R = polaronR .d3 (4/J))
    (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L) (hc : 0 ≤ C₀)
    (ha : |aZ-exchangeDensity 3| ≤ ε) (hb : 0 ≤ b)
    (hd : holeDensity .d3 L h ≤ cutoff .d3 J (8*b))
    (hδ : 0 < δ) (hm : |R^2*μ-kappaConst .d3| ≤ δ/8)
    (hε : ε ≤ δ/8) (hR : 1 ≤ R) (hbig : 8*shortFactor .d3 C₀ / δ ≤ R)
    (hE : surfaceZ Z aZ R μ Finset.univ g ψ ≤ δ/8 * vol .d3 R (Finset.univ : Region .d3 L))
    (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (h3 : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hτ : 0 < τ) (hv : ValidCellParams L m l) (hξ : 0 ≤ ξ)
    (H : ∀ [Flex.Mesh], ∀ f : CWave .d3 L, nsq f = 1 →
      let V := vol .d3 R (Finset.univ : Region .d3 L)
      occupation .d3 Finset.univ f ≤ rhoStarConst .d3 * V →
      surfaceEnergy .d3 R (kappaConst .d3) Finset.univ f ≤ δ*V →
      Flex.bad l K τ η f Finset.univ ≤ ξ*V)
    (O : Region .d3 L) :
    surfaceMean q O (badFraction hv hτ q K η (ensemble g hu (Recorded.pure ψ hp.1 hn))) ≤ ξ := by
  apply surfaceMean_le hξ
  intro a hat
  refine averaged_defect ht hh hp hn hg hu D K h3 hk hK (zero_lt_one.trans_le hR)
    hτ hv ?_ (Finset.mem_filter.mp hat).1
  intro _ t
  obtain ⟨h₁,h₂,h₃⟩ := translated_low ht hh hp hn hg hu hj hr hA hL hc ha hb hd hδ hm
    hε hR hbig t hE
  exact H _ h₁ h₂ h₃

end Marginal.RefCells

end FixedU
