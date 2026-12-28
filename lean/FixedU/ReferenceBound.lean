-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ComplexOccupancy
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L n : ℕ} [NeZero L] {ε J C₀ m aZ M : ℝ} {Z : Perturbation d}

lemma grand_coercive (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : ε ≤ 1)
    (ha : |aZ - exchangeDensity d.toNat| ≤ ε)
    (hm : (polaronR d (4/J))^2 * m ≤ M) {g : TJConf (V d L) → ℝ}
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) :
    let R := polaronR d (4/J)
    let I := (Finset.univ : Region d L)
    let f := LocalGauge.gauged g ψ
    R^2 * kinetic d I f - M * occupation d I f ≤
      surfaceZ Z aZ R m I g ψ + (d.toReal + shortFactor d C₀ + 2) * vol d R I * ‖ψ‖^2 := by
  intro R I f
  have hR : 0 < R := polaronR_pos d (by positivity)
  have hV : 0 ≤ vol d R I := by unfold vol; positivity
  have hO : 0 ≤ occupation d I f := Finset.sum_nonneg fun _ _ => by positivity
  have hN : nsq f = ‖ψ‖^2 := LocalGauge.nsq_gauged hg.sq_one hp
  have hs := div_le_div_of_nonneg_right (singlets_linear ht I f) (pow_nonneg hR.le d.toNat)
  rw [hN] at hs
  have hz := (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg R)).trans
    (z_linear hA hL ht hj hc I ψ)
  have ha' := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (mul_nonneg hV (sq_nonneg ‖ψ‖))
  have he' := mul_le_mul_of_nonneg_right he (mul_nonneg hV (sq_nonneg ‖ψ‖))
  have hx := mul_nonneg (Sec1.exchangeDensity_pos d).le (mul_nonneg hV (sq_nonneg ‖ψ‖))
  have hm' := mul_le_mul_of_nonneg_right hm hO
  rw [surface_torus ht,localGrandZ,localGrand,LocalGauge.nsq_gauged hg.sq_one hp]
  unfold I f R at *
  simp only [vol,div_eq_mul_inv] at hx ha' hs he' hz hm' ⊢
  linarith only [hx,ha',hs,he',hz,hm']

theorem recorded_bound (d : Dim) (hc : 0 ≤ C₀) (hM : 0 < M) :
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
    surfaceRecorded Z aZ R m I g f ≤ vol d R I →
    (∑ i, (R^2 * kinetic d I (f.waves g i) + occupation d I (f.waves g i))) ≤
      C * vol d R I := by
  obtain ⟨D,R₀,hD,hr,h⟩ := complex_cube_occupation d (show 0 < 1/(2*M+1) by positivity)
  let B := d.toReal + shortFactor d C₀ + 2
  have hb : 0 < B := by
    have := Sec1.dim_toReal_pos d
    unfold B shortFactor
    positivity
  refine ⟨2 + 2*B + (2*M+1)*D,R₀,by positivity,hr,?_⟩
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

end FixedU
