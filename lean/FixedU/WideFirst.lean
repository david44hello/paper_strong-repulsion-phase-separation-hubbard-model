-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideCap
public import FixedU.PlanarLaw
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

open PlanarStrip

def firstArea (a c C C₂ : ℝ) := Cube.area a c (2*C*(1+massCoeff)*(C₂+1))
def firstHigh (a c b C w c₀ F G : ℝ) :=
  Cube.excess a c b (2*C*(1+massCoeff)+C*w/c₀) F G cap

def hot (q p l kc : ℕ) [NeZero p] (K : Cells .d2 L R w) (ς ζ θ a c b : ℝ)
    (O : Region .d2 L) (Q : Sites .d2 L) (f : CWave .d2 L) (x : Placement L q p l) :=
  hotCharge ((q:ℝ)/R) w a c b (strip ς ζ R kc O Q f x) (bad K θ O Q f x) (empty K θ O Q f x)

lemma first_mean (hq : 2 ≤ q) (hL : 5*q ≤ L) (hw : 24 ≤ w)
    (hr : 2 ≤ R) (hr' : CrudeApply.occR .d2 ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hz : ζ = c₀/w)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (h₂ : 0 ≤ C₂) (hf : nsq f = 1)
    (hπ : SurfaceLaw .d2 R w 10 q O (Exterior.law hq p l O))
    (hv : 0 ≤ vEmptyNoRead2DC p l q K τ η Finset.univ f Q)
    (ht : StripPrice hq p p₁ l l₁ kc W ς ζ R C O Q f)
    (hl : LabelPrice hq p l K τ η θ E F G O Q f) :
    let s := (q:ℝ)/R
    (section8JointLaw2D hq p l).mean (hot q p l kc K ς ζ θ a c b O Q f) ≤
      firstArea a c C C₂/w*s + (c*E)/s*vEmptyNoRead2DC p l q K τ η Finset.univ f Q +
      firstHigh a c b C w c₀ F G/s*min (gamma2D_physC p p₁ l l₁ q W K τ η C₂ Finset.univ f Q) (s^2) := by
  intro s
  have hw0 : 0 < w := by linarith
  have hR : 0 < R := by linarith
  have hs1 : 1 ≤ s := by unfold s; linarith only [hs,hw]
  have h6 : 6*w*R ≤ q := by linarith only [(le_div_iff₀ hR).mp hs,mul_pos hw0 hR]
  have hz0 : 0 ≤ ζ := hz.symm ▸ (div_pos hc₀ hw0).le
  have hm : 0 ≤ massCoeff := by
    have := CrudeApply.occC_pos .d2
    unfold massCoeff
    positivity
  let X := max 0 (cubeKineticC R q f Q - C₂*s^2) + D_pos_physC p₁ l₁ q W R f Q
  have hX : 0 ≤ X := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hQ := ht.trans (first_bound (by omega : 0 < q) hL hr' hs1 (by linarith : 1 ≤ w)
    hc₀ hc₁ hz hz0 le_rfl hC h₂ Q (D_Q_physC p₁ l₁ q W R f Q) hf)
  have hV := empty_cap (K := K) (θ := θ) (f := f) (Q := Q) hq (by linarith : 1 ≤ w)
    hr (by omega) h6 hπ
  have hβ := betaNoRead2DC_nonneg p l q K τ η Finset.univ f Q
  have hy := Cube.mean_charge .d2 (section8JointLaw2D hq p l)
    (Q := strip ς ζ R kc O Q f) (B := bad K θ O Q f) (V := empty K θ O Q f)
    (zero_lt_one.trans_le hs1) hw0 ha hc hb
    (by positivity : 0 ≤ 2*C*(1+massCoeff)*(C₂+1)) hE cap_pos hv hβ hX
    (fun i _ => mul_nonneg (sq_nonneg _) (crudeQ2DC_nonneg ..))
    (fun i _ => nonneg_bad ..)
    (by simpa only [Dim.toNat,Nat.reduceSub,pow_one] using hV)
    (D := 2*C*(1+massCoeff)+C*w/c₀) (F := F) (G := G)
    (by simp only [Dim.toNat,Nat.reduceSub,pow_one]; exact hQ) hl.1 hl.2
  unfold hot
  simpa only [Cube.charge,hotCharge,Dim.toNat,Nat.reduceSub,pow_one,firstArea,firstHigh,
    gamma2D_physC,X,add_assoc,s,cubeKineticC,D_pos_physC] using hy

end Marginal.WideCost

end FixedU
