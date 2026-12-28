-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.JoinError
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

open GluePrice GlueAverage FullCharge CellSurface

variable {d : Dim} {L q b l : ℕ} [NeZero L] {J C₀ ε p aZ m R w ς ζ η : ℝ}

set_option maxHeartbeats 2400000 in
/-- Coupling-independent thresholds for the measured comparison.
The error coefficient 1/w multiplies only the area of the interface.
The second region is snapped after taking the outer offset. -/
theorem measured_reference (d : Dim) {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1)
    (hc : 0 ≤ C₀) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ ε₀ R₀ : ℝ, 0 < η₀ ∧ 0 < ε₀ ∧ 1 ≤ R₀ ∧
    ∀ {J ε η : ℝ}, 0 < J → 0 ≤ ε → ε ≤ ε₀ → η ≤ η₀ → R₀ ≤ polaronR d (4/J) →
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε →
    ∀ aZ : ℝ, Spin.ExchangeLimit Z J aZ → |aZ-exchangeDensity d.toNat| ≤ ε →
    ∀ e : ℝ → ℝ, HasLimit d (Z.excess J) e →
    ∀ m : ℝ, Supports e (cutoff d J ν) m →
    let R := polaronR d (4/J)
    let P := pressure e (cutoff d J ν) m / J
    ∀ (q l : ℕ) (hq : 2 ≤ q), 1000*w ≤ (q:ℝ)/R → CorrectPeriod R (ς*ζ) q →
    w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∃ h ≤ torusSites d L, holeDensity d L h ≤ cutoff d J ν ∧ cutoff d J ν - ξ ≤ holeDensity d L h ∧
    ∀ {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g),
    ∃ (φ : Vec d L) (hφ : φ ∈ sectorP d L h) (hn : ‖φ‖ = 1),
    let Λ := (Finset.univ : Region d L)
    let Φ := Recorded.pure φ hφ.1 hn
    surfaceZ Z aZ R m Λ g φ ≤ (-P+ξ) * vol d R Λ ∧
    ∀ {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
      {b k : ℕ} (hp : CellParams L b l) (K K' : Cells d L R w)
      (S : Region d L), S ⊆ corners d L q →
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq b l O
    O.Nonempty → (Oᶜ).Nonempty →
    ∃ hnon : ∀ z : Draw d L q b l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty,
    ∀ τ : ℝ, 0 < τ → ∀ ψ : Recorded d L k, SectorMixture (amplitudes g ψ.ψ) →
    -P * ρ.mean (vol d R) - ξ * vol d R Λ - 1/w * area q R O ≤
      ρ.mean (fun I => surfaceRecorded Z aZ R m I g ψ) +
      meanCharge hq hp K K' O C₀ ε ς ζ η τ hg.sq_one hu ψ Φ hnon := by
  obtain ⟨a,δ,A,ha,hδ,hA,hjoin⟩ := join_average d hw hς hs hζ hζw
  obtain ⟨b,δ',B,hb,hδ',_,hdraw⟩ := draw_thresholds d hw hς hs hζ hζw
  have hw' : 0 < w := by linarith
  let σ := allowance d w
  have hσ : 0 < σ := allowance_pos d hw'
  obtain ⟨ε₁,T,he₁,hT,hscale⟩ := shifted_scale d hν hν' hc (lt_min hδ hδ') hσ
  refine ⟨min a b,min ε₁ (min 1 σ),max (max A B) (max T (2 * totalBoundary d C₀ 1 * w)),
    lt_min ha hb,lt_min he₁ (lt_min one_pos hσ),?_,?_⟩
  · exact (show (1:ℝ) ≤ 2 by norm_num).trans (hA.trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  intro J ε η hj he he' hη hR Z hz aZ hlim haZ e hel m hm R P q l hq hq' hper hl hu ξ hξ
  obtain ⟨⟨hAR,hBR⟩,hTR,hbig⟩ := (show (A ≤ R ∧ B ≤ R) ∧ T ≤ R ∧ 2*totalBoundary d C₀ 1*w ≤ R by
    simpa only [max_le_iff] using hR)
  have hr0 := zero_lt_one.trans_le (hT.trans hTR)
  have hε := (le_min_iff.mp he').1
  obtain ⟨hε1,hεσ⟩ := le_min_iff.mp (le_min_iff.mp he').2
  obtain ⟨hx,_,hμ0,hμ,hP,hsea⟩ := hscale hj hε hTR Z hz e hel m hm
  let r := min σ (ξ/2)
  have hr : 0 < r := lt_min hσ (half_pos hξ)
  have hr' : r ≤ ξ/2 := min_le_right _ _
  have hrs : r ≤ σ := min_le_left _ _
  have hgcost := geometric_cost d hw' hr0 hbig hε1
  filter_upwards [reference_states hj hlim hel hx hm hr,hsea,
    eventually_gt_atTop (2*Z.range),eventually_gt_atTop (2*q)] with L h₁ h₂ hL hqL
  intro inst ht hd
  let μ := shifted d R m C₀
  have hbulk : seaBulkDefect d L R μ ≤ σ := h₂
  have hdraw' := hdraw hBR (le_min_iff.mp hη).2 hμ0 (le_min_iff.mp hμ).2 hqL hd hq' hl hu hper
  obtain ⟨p,hp,k,hk,hkd,hdk,hφ⟩ := h₁ ht
  refine ⟨k,hk,hkd,le_trans (by linarith only [hr',hξ]) hdk,?_⟩
  intro g hg
  obtain ⟨hmin,_,φ,hφ,h1,hf⟩ := hφ g hg
  refine ⟨φ,hφ,h1,?_⟩
  intro Λ Φ
  change |p-P| ≤ r at hp
  have hvol : 0 < vol d R Λ := volume_pos _ _ hr0
  refine ⟨hf.trans (mul_le_mul_of_nonneg_right (by linarith only [hr',(abs_le.mp hp).1]) hvol.le),?_⟩
  intro u hU b' n hcell K K' S hS O ρ ho ho'
  refine ⟨hdraw'.nonempty hcell hS ho ho',?_⟩
  intro τ hτ ψ hψ
  have hcap : seaBulkDefect d L R μ + 2*ε + p ≤ 5*σ := by
    have hP' : P ≤ σ := hP.2
    linarith only [hbulk,hεσ,(abs_le.mp hp).2,hrs,hP']
  have hφ' : surfaceRecorded Z aZ R m Λ g Φ ≤ (-p+r) * vol d R Λ := by
    simpa only [surfaceRecorded,Φ,Recorded.pure,Fin.sum_univ_one] using hf
  have hresult := hjoin hAR (le_min_iff.mp hη).1 Z hz hL ht hj hc he hg haZ rfl hmin
    (le_min_iff.mp hμ).1 hdraw' K K' hq hcell S hS ho ho' ψ Φ hτ hψ (pure_mixture hk hφ h1)
    hU (by positivity : 0 ≤ 5*σ) hr.le hcap hφ'
  have hv : ρ.mean (vol d R) ≤ vol d R Λ :=
    (ρ.mean_le fun I _ => GlueAverage.vol_mono hr0 I).trans_eq (ρ.mean_const _)
  have hv0 : 0 ≤ ρ.mean (vol d R) :=
    Finset.sum_nonneg fun I _ => mul_nonneg (ρ.nonnegative _) (by unfold vol; positivity)
  exact replace_pressure hv0 hv hgcost (area_nonneg q hr0 O) hr.le hr' hp hresult

end Marginal

end FixedU
