-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReferenceBound
public import FixedU.ReferenceLoad
public import FixedU.PlanarJoin
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
variable {C₀ M : ℝ}

private theorem recorded_two (d : Dim) (hc : 0 ≤ C₀) (hM : 0 < M) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧
    ∀ J : ℝ, 0 < J → R₀ ≤ polaronR d (4/J) →
    let R := polaronR d (4/J)
    ∀ ε : ℝ, ε ≤ 1 → ∀ Z : Perturbation d, Z.Admissible J C₀ ε →
    ∀ aZ : ℝ, |aZ - exchangeDensity d.toNat| ≤ ε →
    ∀ m : ℝ, R^2 * m ≤ M →
    ∀ L : ℕ, ∀ [NeZero L], IsEvenTorusSize L → 2*Z.range < L → R ≤ L →
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
    ∀ (n : ℕ) (f : Recorded d L n),
    let I := (Finset.univ : Region d L)
    surfaceRecorded Z aZ R m I g f ≤ 2 * vol d R I →
    (∑ i, (R^2 * kinetic d I (f.waves g i) + occupation d I (f.waves g i))) ≤
      C * vol d R I := by
  obtain ⟨D,R₀,hD,hr,h⟩ := complex_cube_occupation d (show 0 < 1/(2*M+1) by positivity)
  let B := d.toReal + shortFactor d C₀ + 2
  have hb : 0 < B := by
    have := Sec1.dim_toReal_pos d
    unfold B shortFactor
    positivity
  refine ⟨4 + 2*B + (2*M+1)*D,R₀,by positivity,hr,?_⟩
  intro J hj hr' R ε he Z hA aZ ha m hm L inst ht hL hsize g hg n f I hf
  have hR : 0 < R := zero_lt_one.trans_le (hr.trans hr')
  have heq : cube L (0 : V d L) = I := by
    ext x; simp [I,cube,ZMod.val_lt]
  have hvol : ((L:ℝ)/R)^d.toNat = vol d R I := by
    rw [div_pow,vol,Finset.card_univ,card_site,Nat.cast_pow]
  have each (i : Fin n) :
      (2*M+1) * occupation d I (f.waves g i) ≤ R^2 * kinetic d I (f.waves g i) +
        (2*M+1)*D * vol d R I * ‖f.ψ i‖^2 := by
    have hocc := h (by have := ht.1; omega : 3 ≤ L) le_rfl hr'
      ((one_le_div hR).mpr hsize) (0 : V d L) (f.waves g i)
    have hnorm : nsq (f.waves g i) = ‖f.ψ i‖^2 := LocalGauge.nsq_gauged hg.sq_one (f.projected i)
    rw [heq,hvol,hnorm] at hocc
    have hm1 : 0 < 2*M+1 := by positivity
    have hu := mul_le_mul_of_nonneg_left hocc hm1.le
    rw [mul_add,← mul_assoc,mul_one_div_cancel hm1.ne',one_mul] at hu
    linarith only [hu]
  have hd (i : Fin n) : R^2 * kinetic d I (f.waves g i) + occupation d I (f.waves g i) ≤
      2 * surfaceZ Z aZ R m I g (f.ψ i) +
        (2*B + (2*M+1)*D) * vol d R I * ‖f.ψ i‖^2 := by
    have hb' : R^2 * kinetic d I (f.waves g i) - M * occupation d I (f.waves g i) ≤
        surfaceZ Z aZ R m I g (f.ψ i) + B * vol d R I * ‖f.ψ i‖^2 :=
      grand_coercive hA hL ht hj hc he ha hm hg (f.projected i)
    linarith only [hb',each i]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,f.unit,mul_one] at hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  unfold surfaceRecorded at hf
  linarith only [hs,hf]

namespace Marginal.WideCost

theorem bounded_reference {C₀ : ℝ} (hc : 0 ≤ C₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop,
    ∀ {J ε : ℝ}, 0 < J → R = polaronR .d2 (4/J) → ε ≤ 1 →
    ∀ {Z : Perturbation .d2} {aZ : ℝ}, Z.Admissible J C₀ ε →
    Spin.ExchangeLimit Z J aZ → |aZ - exchangeDensity 2| ≤ ε →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ {g : TJConf (V .d2 L) → ℝ} {m p δ : ℝ}, IsLocalGauge (torusGraph 2 L) g →
      |R^2*m-kappaConst .d2| ≤ 1 → MinimumAt Z aZ R m p g → δ ≤ 1 →
    ∀ (φ : Vec .d2 L), φ ∈ projectedSpace (V .d2 L) → ‖φ‖ = 1 →
    let Λ := (Finset.univ : Region .d2 L)
    let Φ := LocalGauge.gauged g φ
    surfaceZ Z aZ R m Λ g φ ≤ (-p+δ)*vol .d2 R Λ →
    R^2*kinetic .d2 Λ Φ + occupation .d2 Λ Φ ≤ B*vol .d2 R Λ := by
  let M := kappaConst .d2 + 1
  have hM : 0 < M := add_pos (Sec1.kappaConst_pos .d2) one_pos
  obtain ⟨B,R₀,hB,hr,h⟩ := recorded_two .d2 hc hM
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro J ε hj hRJ he Z aZ hZ ha hA
  subst R
  filter_upwards [ha 1 one_pos,eventually_gt_atTop (2*Z.range),
      eventually_ge_atTop ⌈polaronR .d2 (4/J)⌉₊] with L hL hzl hsize
  intro _ ht g m p δ hg hm hmin hd φ hp hn Λ Φ href
  have hshift : shiftCost Z J aZ L ≤ 1 := by
    unfold shiftCost
    linarith only [(abs_le.mp (hL ht)).1]
  obtain ⟨ψ,hψ,h1,hcost⟩ := canonical_ground (d := .d2) hj ht hg Z aZ m (Nat.zero_le _)
  have hzero : canonicalCost Z J m L 0 = 0 := by
    simp [canonicalCost,Perturbation.excess,excessY,holeDensity,NeZero.ne L]
  have hlow := hmin.2 ⟨ψ,⟨hψ.1,h1⟩,rfl⟩
  rw [hcost,hzero,zero_div,zero_add] at hlow
  have hpres := le_of_mul_le_mul_right hlow (scaled_positive hj .d2 L)
  have hs : polaronR .d2 (4/J) ≤ (L:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hsize)
  have hm' : polaronR .d2 (4/J) ^ 2 * m ≤ M := by
    unfold M
    linarith only [(abs_le.mp hm).2]
  have hh := h J hj hR ε he Z hZ aZ hA m hm' L ht hzl hs g hg 1 (Recorded.pure φ hp hn)
  simp only [surfaceRecorded, Fin.sum_univ_one] at hh
  exact hh (href.trans (mul_le_mul_of_nonneg_right (by linarith only [hd,hpres,hshift])
    (scaled_positive hj .d2 L).le))
end Marginal.WideCost

end FixedU
