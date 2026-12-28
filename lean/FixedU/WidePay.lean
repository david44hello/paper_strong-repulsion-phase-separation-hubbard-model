-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideTotal
public import FixedU.WideSigns
public import FixedU.WideCorners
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

open SquareTJ.WideStripZ
variable {C₁ Cw H : ℝ}

set_option maxHeartbeats 1200000 in
theorem pay {v : TJConf (V .d2 L) → ℝ} {φ : Vec .d2 L} {k : ℕ}
    (ht : IsEvenTorusSize L) (hk : k ≤ torusSites .d2 L) (hφ : φ ∈ sectorP .d2 L k)
    (h1 : ‖φ‖ = 1) (hv : IsLocalGauge (torusGraph 2 L) v) (hg : g = LocalGauge.gauged v φ)
    (hf : nsq f = 1)
    (hload : R^2*kinetic .d2 Finset.univ g + occupation .d2 Finset.univ g ≤
      B*vol .d2 R (Finset.univ : Region .d2 L))
    (hq : 2 ≤ q) (hd : q ∣ L) (hL : 5*q ≤ L) (hw : 24 ≤ w)
    (hr : 2 ≤ R) (hr' : CrudeApply.occR .d2 ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁) (hl : 2*l ≤ L) (hl₁ : 2*l₁ ≤ L)
    (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hz : ζ = c₀/w)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G) (h₂ : 0 ≤ C₂)
    (hπ : SurfaceLaw .d2 R w 10 q O (Exterior.law hq p l O))
    (hO : ∃ S ⊆ corners .d2 L q, O = S.biUnion (cube q))
    (hn : ∀ z : Draw .d2 L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
    (hstrip : ∀ Y : Region .d2 L, EitherSurface R w q Y →
       ∀ Q ∈ corners .d2 L q, ∀ f : CWave .d2 L, nsq f = 1 → StripPrice hq p p₁ l l₁ kc W ς ζ R C Y Q f)
    (hlab : ∀ Y : Region .d2 L, EitherSurface R w q Y → (∀ x : Placement L q p l, (snap Y x).Nonempty) →
       ∀ Q ∈ corners .d2 L q, ∀ f : CWave .d2 L, nsq f = 1 → LabelPrice hq p l K τ η θ E F G Y Q f)
    (hprice : Rates C₁ Cw a c b B C C₂ w c₀ ζ E F G) (hH : H ≤ fringe/w) :
    let s := (q:ℝ)/R
    let X := surfaceCubes .d2 q O
    let γ := gamma2D_physC p p₁ l l₁ q W K τ η C₂ Finset.univ f
    charges (p := p) (l := l) hq K O kc ς ζ θ a c b f g + H*area q R O ≤
      (C₁/w+C₁*nuEmpty2DC p l q K τ η g+Cw*nuBad2DC p l q K τ η g+
        Cw*nuD2DC p₁ l₁ q W R g)*s*(X.card:ℝ) +
      C₁/s * (∑ i ∈ X, vEmptyNoRead2DC p l q K τ η Finset.univ f i) +
      Cw/s * (∑ i ∈ X, min (γ i) (s^2)) := by
  intro s X γ
  have hw0 : 0 < w := by linarith
  have hr0 : 0 < R := by linarith
  have hs0 : 0 < s := by unfold s; linarith only [hw,hs]
  obtain ⟨hu,hu',hd',hv',hγ⟩ := signs (p := p) (p₁ := p₁) (l := l) (l₁ := l₁) (q := q) K W τ η C₂ f g
  obtain ⟨S,hS,he⟩ := hO
  have hy : EitherSurface R w q O := ⟨S,hS,Or.inl he⟩
  let Y := Geometry.outerSet (gap R w) O
  have hy' : EitherSurface R w q Y := ⟨S,hS,Or.inr (congrArg (Geometry.outerSet (gap R w)) he)⟩
  have hn₁ (x : Placement L q p l) : (snap O x).Nonempty := by
    have heq : left O (x,x.2) = snap O x := snapped_eq ..
    rw [← heq]
    exact (hn (x,x.2)).1
  have hn₂ (x : Placement L q p l) : (snap Y x).Nonempty := by
    have heq : right (gap R w) O (x,x.2) = snap Y x := snapped_eq ..
    rw [← heq]
    exact (hn (x,x.2)).2
  have hgt (t : Sites .d2 L) : nsq (translateWaveC t g) = 1 := by
    refine (nsq_translateWaveC t g).trans ?_
    rw [hg]
    exact (LocalGauge.nsq_gauged (g := v) hv.sq_one hφ.1).trans (by rw [h1,one_pow])
  have hz' : 0 < ζ := hz.symm ▸ div_pos hc₀ hw0
  have hzw : ζ ≤ 1/w := hz.symm ▸ div_le_div_of_nonneg_right hc₁ hw0.le
  rw [split_charges]
  have heA : area q R O = (X.card:ℝ)*s := by unfold area; rw [show Dim.d2.toNat-1=1 by rfl,pow_one]
  rw [heA]
  refine sum_costs X _ _ _ _ hs0 hw0 hu hu' hd' hv' hγ hprice hH ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).1
    exact first_mean hq hL hw hr hr' hs hc₀ hc₁ hz ha hc hb hC hE h₂ hf hπ (hv' i)
      (hstrip O hy i hi' f hf) (hlab O hy hn₁ i hi' f hf)
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).1
    have hm := mean_strip ht hk hφ h1 hv hg hload hq hd hw0 hr0 hz' hzw hC hB
      (fun t => hstrip Y hy' i hi' _ (hgt t))
    dsimp only at hm
    rw [shift_D hp₁ hl₁ hd W R g hi'] at hm
    obtain ⟨hb',he'⟩ := shift_labels hp hl (by omega : 0 < q) hd K hkq hk0 hr0 hw0 W τ η g hi'
    exact cold_mean hq hs0 hc hb hF hG hE (fun t => hlab Y hy' hn₂ i hi' _ (hgt t)) _ hm hb' he'

end Marginal.WideCost

end FixedU
