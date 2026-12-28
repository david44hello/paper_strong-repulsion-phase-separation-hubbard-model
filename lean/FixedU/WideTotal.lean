-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideCosts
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

variable {C₁ Cw : ℝ}

structure Rates (C₁ Cw a c b B C C₂ w c₀ ζ E F G : ℝ) : Prop where
  area : firstArea a c C C₂ + refArea c C B + fringe ≤ C₁
  first : c*E ≤ C₁
  empty : refEmpty c E ≤ C₁
  high : firstHigh a c b C w c₀ F G ≤ Cw
  bad : refBad b c F G ≤ Cw
  defect : c*(C/ζ) ≤ Cw

lemma sum_costs {ι : Type} (X : Finset ι) {s u v r h : ℝ}
    (H T V γ : ι → ℝ) (hs : 0 < s) (hw : 0 < w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hV : ∀ i, 0 ≤ V i) (hγ : ∀ i, 0 ≤ γ i)
    (ht : Rates C₁ Cw a c b B C C₂ w c₀ ζ E F G)
    (hh : h ≤ fringe/w)
    (hH : ∀ i ∈ X, H i ≤ firstArea a c C C₂/w*s + (c*E)/s*V i +
      firstHigh a c b C w c₀ F G/s*min (γ i) (s^2))
    (hT : ∀ i ∈ X, T i ≤
      (refArea c C B/w + refEmpty c E*u + refBad b c F G*v + c*(C/ζ)*r)*s) :
    (∑ i ∈ X, H i) + (∑ i ∈ X, T i) + h*((X.card:ℝ)*s) ≤
      (C₁/w+C₁*u+Cw*v+Cw*r)*s*(X.card:ℝ) + C₁/s*(∑ i ∈ X, V i) +
        Cw/s*(∑ i ∈ X, min (γ i) (s^2)) := by
  have he : h*((X.card:ℝ)*s) = ∑ _ ∈ X, h*s := by
    rw [Finset.sum_const,nsmul_eq_mul]; ring
  let A := C₁/w+C₁*u+Cw*v+Cw*r
  have he' : A*s*(X.card:ℝ) = ∑ _ ∈ X, A*s := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  unfold A at he'
  rw [he,he',Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have ha := div_le_div_of_nonneg_right ht.area hw.le
  rw [add_div,add_div] at ha
  have hb := mul_le_mul_of_nonneg_right (show
      firstArea a c C C₂/w + (refArea c C B/w + refEmpty c E*u + refBad b c F G*v + c*(C/ζ)*r) + h ≤ A by
    unfold A
    linarith only [ha,hh,mul_le_mul_of_nonneg_right ht.empty hu,
      mul_le_mul_of_nonneg_right ht.bad hv,mul_le_mul_of_nonneg_right ht.defect hr]) hs.le
  have hx := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht.first hs.le) (hV i)
  have hy := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht.high hs.le)
    (le_min (hγ i) (sq_nonneg s))
  unfold A at hb
  linarith only [hb,hx,hy,hH i hi,hT i hi]

lemma absorb {s P ε U D T V z t x : ℝ} (h : -P*U - ε*V ≤ D+T+z)
    (h' : T+z ≤ t+s+x) :
    -P*U - ε*V - t - s - x ≤ D := by linarith only [h,h']

end Marginal.WideCost

end FixedU
