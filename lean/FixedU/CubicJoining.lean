-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefAverage
public import FixedU.ReferenceBound
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage FullCharge
namespace Marginal.Reference
open RefCells
variable {L q m l k h : ℕ} [NeZero L] {R w τ η η' ς ζ J b ξ C₀ C₂ : ℝ}

def budget (C C₀ C₂ R w b η ς ζ : ℝ) (q : ℕ) (O : Region .d3 L)
    (K : Cells .d3 L R w) (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ (Fin k)) :=
  let a := Cube.hotRate .d3 C₀
  let c := Cube.coldRate .d3
  let H := totalBadFactor .d3 w ς ζ 24
  firstPrice q R w (Cube.areaRate a c ς C₂) (c*Cube.emptyRate .d3)
    (Cube.defectRate a c H ς w η) O (recordEmpty hp hτ q K η f)
    (fun z => recordBeta hp hτ q K η f z + Cube.surplus R C₂ q f z) +
    (1/w + stripRate ς C / w + areaCharge .d3 w b) * area q R O

/-- The comparison still exposes precisely one observable of the torus
reference. Its bad fraction is taken after the same complete smooth
reading as the first-side charges, over physical translations. -/
def Comparison (Z : Perturbation .d3) (C C₀ C₂ J aZ μ P b w ς ζ η : ℝ) (hτ : 0 < τ)
    (hq : 2 ≤ q) (ξ : ℝ) (L : ℕ) [NeZero L] : Prop :=
  let R := polaronR .d3 (4/J)
  let l := Exterior.side R
  let Λ := (Finset.univ : Region .d3 L)
  ∃ h ≤ torusSites .d3 L, holeDensity .d3 L h ≤ cutoff .d3 J (8*b) ∧
    ∀ {g : TJConf (V .d3 L) → ℝ} (_hg : IsLocalGauge (torusGraph 3 L) g),
    ∃ (φ : Vec .d3 L) (hφ : φ ∈ sectorP .d3 L h) (hn : ‖φ‖ = 1),
    let Φ := Recorded.pure φ hφ.1 hn
    surfaceZ Z aZ R μ Λ g φ ≤ (-P+ξ) * vol .d3 R Λ ∧
    ∀ {u : V .d3 L → Occupation .d3 L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
      {m k : ℕ} (hp : CellParams L m l) (K K' : Cells .d3 L R w)
      (_G : Grid .d3 L q), K'.k ∣ q → K'.offset = 0 →
      ∀ S : Region .d3 L, S ⊆ corners .d3 L q →
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq m l O
    let hv := validCellParams_iff_cellParams.mpr hp
    O.Nonempty → (Oᶜ).Nonempty →
    surfaceMean q O (badFraction hv hτ q K' η (ensemble g hu Φ)) ≤
      RefCells.tolerance .d3 w b η ς ζ →
    ∀ ψ : Recorded .d3 L k, SectorMixture (amplitudes g ψ.ψ) →
    -P * ρ.mean (vol .d3 R) - ξ * vol .d3 R Λ ≤
      ρ.mean (fun I => surfaceRecorded Z aZ R μ I g ψ) +
      budget C C₀ C₂ R w b η ς ζ q O K hv hτ (amplitudes g ψ.ψ)

set_option maxHeartbeats 2800000 in
theorem cubic_join (hc : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b w ς ζ : ℝ}, 0 < b → b < 1/8 → 24 ≤ w →
    0 < ς → ς < 1 → CrudeApply.pathConst .d3 * ς ≤ 1/2 →
    ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4 →
    0 < ζ → ζ*w ≤ 1/100 →
    ∃ η₀ ε₀ : ℝ, 0 < η₀ ∧ 0 < ε₀ ∧
    ∀ {C₂ η' η τ : ℝ}, 0 ≤ C₂ → 0 < η' → η' ≤ η₀ → 2*η' < rhoStarConst .d3 →
      0 < η → 2*η ≤ cellsEta0 .d3 w η' → η ≤ b * rhoStarConst .d3 / 2 →
    ∀ hτ : 0 < τ, ∀ᶠ R : ℝ in atTop,
    ∀ {J ε : ℝ}, 0 < J → R = polaronR .d3 (4/J) → 0 ≤ ε → ε ≤ ε₀ →
    ∀ Z : Perturbation .d3, Z.Admissible J C₀ ε →
    ∀ aZ : ℝ, Spin.ExchangeLimit Z J aZ → |aZ-exchangeDensity 3| ≤ ε →
    ∀ e : ℝ → ℝ, HasLimit .d3 (Z.excess J) e →
    ∀ μ : ℝ, Supports e (cutoff .d3 J (8*b)) μ →
    let P := pressure e (cutoff .d3 J (8*b)) μ / J
    let l := Exterior.side R
    ∀ (q : ℕ) (hq : 2 ≤ q), 1000*w ≤ (q:ℝ)/R → CorrectPeriod R (ς*ζ) q →
    w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    Comparison Z C C₀ C₂ J aZ μ P b w ς ζ η hτ hq ξ L := by
  have hκ := Sec1.kappaConst_pos .d3
  obtain ⟨C,U,hC,hU,hload⟩ := recorded_bound .d3 hc (show 0 < kappaConst .d3 + 1 by positivity)
  refine ⟨C,hC,?_⟩
  intro b w ς ζ hb hb8 hw hς hs hpath hshell hζ hζw
  have hν : 0 < 8*b := by positivity
  have hν' : 8*b < 1 := by linarith
  have hw' : 0 < w := by linarith
  obtain ⟨a,r,A,ha,hr,hA,hjoin⟩ := measured_reference .d3 hν hν' hc hw hς hs hζ hζw
  obtain ⟨a',δ,B,ha',hd,hB,hdraw⟩ := draw_thresholds .d3 hw hς hs hζ hζw
  obtain ⟨r',T,hr',hT,hscale⟩ := shifted_scale .d3 hν hν' hc (lt_min hd one_pos) one_pos
  let ε₀ := min r (min r' 1)
  have hε : 0 < ε₀ := lt_min hr (lt_min hr' one_pos)
  have hε1 : ε₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min a a',ε₀,lt_min ha ha',hε,?_⟩
  intro C₂ η' η τ h₂ he' he hρ hη het hηb hτ
  have hz : ζ < 1/w := (lt_div_iff₀ hw').mpr (by linarith only [hζw])
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B,eventually_ge_atTop T,
    eventually_ge_atTop U,surface_bound hb hηb hτ hς hpath hshell hζ (by linarith : 8 ≤ w)
      hz h₂ he' hρ hη het hC.le hε1 C₀] with R hA' hB' hT' hU' hbound
  intro J ε hj hR _ hε' Z hz' aZ hlim haZ e hel μ hm P l q hq hq' hper hl hu ξ hξ
  subst R
  let R := polaronR .d3 (4/J)
  have hR0 := zero_lt_one.trans_le (hA.trans hA')
  have hZ := Perturbation.increase hj hz' hε'
  have hx := haZ.trans hε'
  obtain ⟨_,hμ,hμ0,hμ',hP,_⟩ := hscale hj
    ((min_le_right _ _).trans (min_le_left _ _) : ε₀ ≤ r') hT' Z hZ e hel μ hm
  let x := min ξ (min 1 (b * rhoStarConst .d3 / R^Dim.d3.toNat))
  have hx0 : 0 < x := lt_min hξ (lt_min one_pos (div_pos (mul_pos hb (Sec1.rhoStarConst_pos _))
    (pow_pos hR0 _)))
  have hx1 : x ≤ ξ := min_le_left _ _
  have hx2 := (show x ≤ min 1 (b * rhoStarConst .d3 / R^Dim.d3.toNat) from min_le_right _ _)
  have hjn := hjoin hj hε.le (min_le_left _ _) (le_min_iff.mp he).1 hA' Z hZ aZ hlim hx
    e hel μ hm q l hq hq' hper hl hu x hx0
  filter_upwards [hjn,eventually_gt_atTop (2*q),eventually_gt_atTop (2*Z.range),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with L hjL hqL hZL hRL
  intro inst ht hd
  unfold Comparison
  intro R' l' Λ
  obtain ⟨k,hk,hk',hlo,hφ⟩ := hjL ht hd
  refine ⟨k,hk,hk',?_⟩
  intro g hg
  obtain ⟨φ,hφ,h1,hhφ⟩ := hφ hg
  refine ⟨φ,hφ,h1,?_⟩
  intro Φ
  obtain ⟨hE,hf⟩ := hhφ
  have hv := volume_pos .d3 L hR0
  refine ⟨hE.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hx1) hv.le),?_⟩
  have hEP : surfaceRecorded Z aZ R μ Λ g Φ ≤ vol .d3 R Λ := by
    simp only [surfaceRecorded,Φ,Recorded.pure,Fin.sum_univ_one]
    exact hE.trans (mul_le_of_le_one_left hv.le (by linarith only [hP.1,(le_min_iff.mp hx2).1]))
  have hcφ : load R Λ g Φ ≤ C * vol .d3 R Λ := by
    rw [sum_load]
    exact hload J hj hU' ε₀ hε1 Z hZ aZ hx μ
      (by linarith only [(abs_le.mp (hμ.trans (min_le_right _ _))).2]) L ht hZL hRL g hg 1 Φ hEP
  intro u hU m j hp K K' G hkq hoff S hS O ρ hp' ho ho' hbad ψ hψ
  obtain ⟨hn,htest⟩ := hf (k := j) hU hp K K' S hS ho ho'
  have hresult := htest τ hτ ψ hψ
  have D := hdraw hB' (le_min_iff.mp he).2 hμ0 (le_min_iff.mp hμ').1 hqL hd hq' hl hu hper
  have hden := density_lower hj (rfl : R = polaronR .d3 (4/J))
    ((le_div_iff₀ (pow_pos hR0 _)).mp (le_min_iff.mp hx2).2) hlo
  have H := hbound hg hU ψ Φ hq hp K K' G hkq hoff D hS hper hcφ _ hden
    (reference_density ht hR0 hk hg hU hφ h1) hbad ho hn
  unfold budget
  dsimp only [R',R,Λ,P,ρ,O,hp'] at hresult H ⊢
  linarith only [hresult,H,mul_le_mul_of_nonneg_right hx1 hv.le]

end Marginal.Reference

end FixedU
