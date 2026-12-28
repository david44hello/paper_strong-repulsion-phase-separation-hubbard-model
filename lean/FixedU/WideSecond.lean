-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideInputs
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open SquareTJ.Wide.SingleLocal SquareTJ.PlanarZ
namespace Marginal.WideCost

variable {L p p₁ q l l₁ kc : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f g : CWave .d2 L} {Q : Sites .d2 L}

def cold (q p l kc : ℕ) [NeZero p] (K : Cells .d2 L R w) (ς ζ θ c b : ℝ)
    (O : Region .d2 L) (Q : Sites .d2 L) (f : CWave .d2 L) (x : Placement L q p l) :=
  coldCharge ((q:ℝ)/R) w c b (strip ς ζ R kc O Q f x) (bad K θ O Q f x) (empty K θ O Q f x)

def refArea (c C B : ℝ) := c*50*C*B+c
def refBad (b c F G : ℝ) := 9*(b*F+c*G)
def refEmpty (c E : ℝ) := 9*c*E

/-- For the reference state the translated positive part is averaged
after taking the positive part, exactly as in the definition of ν_D. -/
lemma mean_strip {v : TJConf (V .d2 L) → ℝ} {φ : Vec .d2 L} {k : ℕ}
    (ht : IsEvenTorusSize L) (hk : k ≤ torusSites .d2 L) (hp : φ ∈ sectorP .d2 L k)
    (h1 : ‖φ‖ = 1) (hv : IsLocalGauge (torusGraph 2 L) v) (hg : g = LocalGauge.gauged v φ)
    (hload : R^2*kinetic .d2 Finset.univ g + occupation .d2 Finset.univ g ≤
      B*vol .d2 R (Finset.univ : Region .d2 L))
    (hq : 2 ≤ q) (hd : q ∣ L) (hw : 0 < w) (hr : 0 < R)
    (hz : 0 < ζ) (hzw : ζ ≤ 1/w) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hs : ∀ t, StripPrice hq p p₁ l l₁ kc W ς ζ R C O Q (translateWaveC t g)) :
    let π := Outside.unifSiteLaw .d2 L
    let s := (q:ℝ)/R
    π.mean (fun t => (section8JointLaw2D hq p l).mean
      (strip ς ζ R kc O Q (translateWaveC t g))) ≤
      (50*C*B/w + C/ζ * π.mean (fun t => D_pos_physC p₁ l₁ q W R (translateWaveC t g) Q/s^2))*s := by
  intro π s
  choose u hu he using Square.exact_signs ht hk hp hv
  let Φ := Recorded.pure φ hp.1 h1
  have hb : Reference.load R Finset.univ v Φ ≤ B*vol .d2 R (Finset.univ : Region .d2 L) := by
    rw [Reference.sum_load,Fin.sum_univ_one]
    rw [hg] at hload
    exact hload
  have h := PlanarStrip.reference_bound hv hu hr (by omega : 0 < q) hd hC hB hz hz.le hw
    (by linarith only [hzw,show 2/w = 2*(1/w) by ring] : ζ+ζ ≤ 2/w) Φ hb Q (fun t => D_pos_physC p₁ l₁ q W R (translateWaveC t g) Q)
  refine le_trans (π.mean_le fun t _ => ?_) h
  refine (hs t).trans_eq ?_
  rw [Reference.sum_load,Fin.sum_univ_one]
  have heq : (Φ.shift hu t).waves v 0 = translateWaveC t g := by rw [hg]; exact he t
  rw [heq]
  rfl

lemma cold_mean (hq : 2 ≤ q) (hs : 0 < (q:ℝ)/R)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hF : 0 ≤ F) (hG : 0 ≤ G) (hE : 0 ≤ E)
    (hl : ∀ t, LabelPrice hq p l K τ η θ E F G O Q (translateWaveC t g)) :
    let s := (q:ℝ)/R
    let π := Outside.unifSiteLaw .d2 L
    let ρ := section8JointLaw2D hq p l
    ∀ D : ℝ,
    π.mean (fun t => ρ.mean (strip ς ζ R kc O Q (translateWaveC t g))) ≤
      (50*C*B/w + C/ζ * D)*s →
    π.mean (fun t => betaNoRead2DC p l q K τ η Finset.univ (translateWaveC t g) Q) ≤
        9*s^2*nuBad2DC p l q K τ η g →
    π.mean (fun t => vEmptyNoRead2DC p l q K τ η Finset.univ (translateWaveC t g) Q) ≤
        9*s^2*nuEmpty2DC p l q K τ η g →
    π.mean (fun t => ρ.mean (cold q p l kc K ς ζ θ c b O Q (translateWaveC t g))) ≤
      (refArea c C B/w + refEmpty c E*nuEmpty2DC p l q K τ η g +
        refBad b c F G*nuBad2DC p l q K τ η g + c*(C/ζ)*D)*s := by
  intro s π ρ D hu hv hx
  have hs0 : 0 < s := hs
  have hba := π.mean_le (fun t _ => (hl t).1)
  have hem := π.mean_le (fun t _ => (hl t).2)
  rw [Law.mean_scale] at hba
  rw [Law.mean_add,Law.mean_scale,Law.mean_scale] at hem
  have hba' := hba.trans (mul_le_mul_of_nonneg_left hv (div_nonneg hF hs.le))
  have hem' := hem.trans (add_le_add (mul_le_mul_of_nonneg_left hx (div_nonneg hE hs.le))
    (mul_le_mul_of_nonneg_left hv (div_nonneg hG hs.le)))
  unfold cold
  simp only [coldCharge,Law.mean_add,Law.mean_const,Law.mean_scale]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu hc)
    (mul_le_mul_of_nonneg_left hba' hb)) (mul_le_mul_of_nonneg_left hem' hc)) le_rfl).trans_eq ?_
  unfold refArea refEmpty refBad
  change (c * ((50*C*B/w+C/ζ*D)*s) + b * (F/s*(9*s^2*_)) +
    c * (E/s*(9*s^2*_) + G/s*(9*s^2*_)) + c/w*s) = _
  simp only [div_eq_mul_inv]
  field_simp
  <;> ring

end Marginal.WideCost

end FixedU
