-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideInputs
public import FixedU.UndopedZ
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

variable {Z : Perturbation .d2} {J C₀ ε aZ pL δ : ℝ}
    {v : TJConf (V .d2 L) → ℝ} {ψ : Vec .d2 L}

lemma exchange_distance (hz : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) (ha : Spin.ExchangeLimit Z J aZ) :
    |aZ - exchangeDensity 2| ≤ ε := by
  obtain ⟨a,hh,h⟩ := exchange_data hz hj hc he
  suffices aZ = a by rw [this]; exact h
  by_contra hn
  have hd : 0 < |aZ-a|/3 := by exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨n,hx,hy⟩ := (side_top.eventually ((ha _ hd).and (hh _ hd))).exists
  have hx' := abs_le.mp (hx (side_size n))
  have hy' := abs_le.mp (hy (side_size n))
  rcases le_total aZ a with hle|hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd hx' hy'
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd hx' hy'
    linarith

def fringe := 1 + 4*shellCoeff .d2

lemma fringe_le (hw : 0 < w) (hr : 0 < R) (he : ε ≤ 1)
    (hbig : totalBoundary .d2 C₀ 1*w ≤ R) :
    totalBoundary .d2 C₀ ε/R + 4*(1/w^2)*shellCoeff .d2*w ≤ fringe/w := by
  have h : totalBoundary .d2 C₀ ε ≤ totalBoundary .d2 C₀ 1 := by
    have hn : 0 ≤ bondCoeff .d2 := by unfold bondCoeff; positivity
    unfold totalBoundary Spin.stripCharge
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) hn
  have h1 : totalBoundary .d2 C₀ ε/R ≤ 1/w := by
    rw [div_le_div_iff₀ hr hw,one_mul]
    exact (mul_le_mul_of_nonneg_right h hw.le).trans hbig
  refine (add_le_add h1 le_rfl).trans_eq ?_
  unfold fringe
  field_simp

lemma trivial (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L) (hl : 8*l ≤ q)
    (hz : Z.Admissible J C₀ ε) (hL : 2*Z.range < L) (ht : IsEvenTorusSize L)
    (_hr : 0 < R) (hmin : MinimumAt Z aZ R m pL v)
    (hψ : ψ ∈ projectedSpace (V .d2 L)) (h1 : ‖ψ‖ = 1)
    (ho : ¬ (O.Nonempty ∧ Oᶜ.Nonempty)) :
    let π := Exterior.law hq p l O
    surfaceCubes .d2 q O = ∅ ∧
      -pL * π.mean (vol .d2 R) ≤ π.mean (fun I => surfaceZ Z aZ R m I v ψ) := by
  intro π
  have ho' : O = ∅ ∨ O = Finset.univ := by
    by_cases h : O.Nonempty
    · have he : Oᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hn => ho ⟨h,hn⟩)
      exact Or.inr (by simpa using congrArg (fun X : Region .d2 L => Xᶜ) he)
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp h)
  constructor
  · rcases ho' with rfl|rfl <;> simp [surfaceCubes,rim,boundary,WeakExchange.thicken]
  rw [← Law.mean_scale]
  refine π.mean_le fun I hi => ?_
  obtain ⟨h₁,h₂⟩ := Exterior.snapped_loc hp hl (Nat.le_of_dvd (NeZero.pos L) hd) hi
  rcases ho' with he|he
  · have hI : I = ∅ := by simpa [he,WeakExchange.thicken] using h₁
    have h0 : Spin.localZ Z (∅ : Region .d2 L) ψ = 0 := by
      simp [Spin.localZ,term_empty_eq_zero hz hL ht,expect]
    simp [hI,surfaceZ,h0,vol,surfaceEnergy,kinetic,bonds,singlets,occupation]
  · have heI : Iᶜ = ∅ := by simpa [he,WeakExchange.thicken] using h₂
    have hI : I = Finset.univ := by simpa using congrArg (fun X : Region .d2 L => Xᶜ) heI
    rw [hI]
    exact hmin.2 ⟨ψ,⟨hψ,h1⟩,rfl⟩

lemma dyadic (h : CorrectPeriod R (ς*ζ) q) :
    ∃ kc : ℕ, ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ) ∧ ((2^kc:ℕ):ℝ) ≤ ς*ζ*R ∧ 2^kc ∣ q := by
  obtain ⟨k,hk,hk',hdiv⟩ := h
  refine ⟨k,?_,by push_cast; exact hk,(pow_dvd_pow 2 (Nat.le_succ k)).trans hdiv⟩
  push_cast
  rw [pow_succ] at hk'
  linarith

end Marginal.WideCost

end FixedU
