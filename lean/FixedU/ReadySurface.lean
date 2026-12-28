-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SmallSurface
public import FixedU.CubicJoining
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage
namespace Marginal.Reference
open RefCells
variable {L h q m l : ℕ} [NeZero L] {R w τ η ξ J b C₀ ε aZ μ δ : ℝ}
  {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ} {ψ : Vec .d3 L}
  {Z : Perturbation .d3}

def Clean (Z : Perturbation .d3) (C C₀ C₂ J aZ μ P b w ς ζ η : ℝ) (hτ : 0 < τ)
    (hq : 2 ≤ q) (ξ : ℝ) (L : ℕ) [NeZero L] : Prop :=
  let R := polaronR .d3 (4/J)
  let l := Exterior.side R
  let Λ := (Finset.univ : Region .d3 L)
  ∀ {g : TJConf (V .d3 L) → ℝ}, IsLocalGauge (torusGraph 3 L) g →
  ∀ {m k : ℕ} (hp : CellParams L m l) (K : Cells .d3 L R w)
    (_G : Grid .d3 L q), K.k ∣ q → K.offset = 0 →
    ∀ S : Region .d3 L, S ⊆ corners .d3 L q →
  let O := S.biUnion (cube q)
  let ρ := Exterior.law hq m l O
  let hv := validCellParams_iff_cellParams.mpr hp
  O.Nonempty → (Oᶜ).Nonempty →
  ∀ ψ : Recorded .d3 L k, SectorMixture (amplitudes g ψ.ψ) →
  -P * ρ.mean (vol .d3 R) - ξ * vol .d3 R Λ ≤
    ρ.mean (fun I => surfaceRecorded Z aZ R μ I g ψ) +
    budget C C₀ C₂ R w b η ς ζ q O K hv hτ (amplitudes g ψ.ψ)

set_option maxHeartbeats 1200000 in
lemma clean_of_comparison {C C₂ P x ς ζ : ℝ} {hq : 2 ≤ q} {hτ : 0 < τ}
    (ht : IsEvenTorusSize L) (h3 : 3*q ≤ L)
    (hj : 0 < J) (hr : R = polaronR .d3 (4/J))
    (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L) (hc : 0 ≤ C₀)
    (ha : |aZ-exchangeDensity 3| ≤ ε) (hb : 0 < b) (hw : 0 < w) (hη : 0 < η)
    (hδ : 0 < δ) (hm : |R^2*μ-kappaConst .d3| ≤ δ/8)
    (hε : ε ≤ δ/8) (hR : 1 ≤ R) (hbig : 8*shortFactor .d3 C₀ / δ ≤ R)
    (hP : 0 ≤ P) (hx : x ≤ ξ) (hx' : x ≤ δ/8)
    (H : ∀ [Flex.Mesh], ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.offset = 0 →
      ∀ f : CWave .d3 L, nsq f = 1 →
      let V := vol .d3 R (Finset.univ : Region .d3 L)
      occupation .d3 Finset.univ f ≤ rhoStarConst .d3 * V →
      surfaceEnergy .d3 R (kappaConst .d3) Finset.univ f ≤ δ*V →
      Flex.bad (Exterior.side R) K τ η f Finset.univ ≤ RefCells.tolerance .d3 w b η ς ζ * V)
    (hjc : Comparison Z C C₀ C₂ J aZ μ P b w ς ζ η hτ hq x L) :
    Clean Z C C₀ C₂ J aZ μ P b w ς ζ η hτ hq ξ L := by
  subst R
  unfold Clean
  intro R l Λ g hg m k hp K G hk hK S hS O ρ hv ho ho' ψ hψ
  obtain ⟨h,hh,hd,hφ⟩ := hjc
  obtain ⟨φ,hφ,hn,hE,hf⟩ := hφ hg
  have hU : ∀ t : V .d3 L, ∃ u, Spin.shiftSigns (d := .d3) t u :=
    fun t => Swap.gauge_exists (comapSign (Spin.shiftO (d := .d3) t) (stdSign _))
  choose u hu using hU
  have hv0 := (volume_pos .d3 L (zero_lt_one.trans_le hR)).le
  have hE' := hE.trans (mul_le_mul_of_nonneg_right (show -P+x ≤ δ/8 by linarith only [hx',hP]) hv0)
  have hB := small_surface ht hh hφ hn hg hu hj rfl hA hL hc ha hb.le hd hδ hm hε hR hbig
    hE' G K h3 hk hK hτ hv (RefCells.tolerance_pos .d3 hw hb hη ς ζ).le (fun [_] => H G K hK) O
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hx hv0) _).trans
    (hf hu hp K K G hk hK S hS ho ho' hB ψ hψ)

end Marginal.Reference

end FixedU
