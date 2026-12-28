-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RegionFloor
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {J aZ m : ℝ} {Z : Perturbation d}
    {ψ : Vec d L} {g : TJConf (V d L) → ℝ}

lemma singlet_gauge (hp : ψ ∈ projectedSpace (V d L))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {x y : V d L} (ha : (torusGraph d.toNat L).Adj x y) :
    expect (singletOp x y) ψ = qf (singletMat x y) (LocalGauge.gauged g ψ) := by
  unfold expect qf
  rw [LocalGauge.inner_eq_gauged hg.sq_one hp, Complex.re_sum]
  refine Finset.sum_congr rfl fun η' _ => ?_
  have h1 : LocalGauge.gauged g (singletOp x y ψ) η' =
      ∑ η, ((singletMat x y η' η : ℝ) : ℂ) * LocalGauge.gauged g ψ η := by
    have h3 : (g η' : ℂ) * g η' = 1 := by
      rw [← Complex.ofReal_mul,hg.sq_one,Complex.ofReal_one]
    have hs := singlet_sum hg.toIsVacancyGauge ψ η' x y
    simp only [ite_eq_left ha] at hs
    unfold LocalGauge.gauged
    rw [← hs,Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    push_cast
    linear_combination ((g η : ℂ) * singletMat x y η' η * ψ (emb η)) * h3
  rw [h1,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul,Complex.inner,mul_comm (starRingEnd ℂ _)]

theorem local_exchange (hp : ψ ∈ projectedSpace (V d L))
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (I : Region d L) :
    singlets d I (LocalGauge.gauged g ψ) = Spin.exchangeOn (d := d) I ψ := by
  rw [singlets,bonds,Finset.sum_filter,Finset.sum_product,Spin.exchangeOn]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split
  · rename_i ha
    exact (singlet_gauge hp hg ha).symm
  · rfl

/-- Uniform outside the holes. Only the boundary strip and the finite
torus normalization error remain, even for disconnected regions. -/
theorem filled_comparison {C₀ ε : ℝ} (hA : Z.Admissible J C₀ ε)
    (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε) (hr : 1 ≤ Z.range) :
    let R := polaronR d (4/J)
    ∃ aZ, Spin.ExchangeLimit Z J aZ ∧ |aZ - exchangeDensity d.toNat| ≤ ε ∧
    ∀ η : ℝ, 0 < η →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
    ∀ I : Region d L, ∀ ψ ∈ projectedSpace (V d L),
    Perturbation.noVacancy (d := d) I ψ → ‖ψ‖ = 1 →
      singlets d I (LocalGauge.gauged g ψ) / R^d.toNat - R^2 * Spin.localZ Z I ψ ≤
        aZ * vol d R I + 2 * (ε + (2*d.toNat:ℕ) * 13) *
          vol d R (Spin.edgeStrip (d := d) Z.range I) +
        η * vol d R (Finset.univ : Region d L) := by
  intro R
  obtain ⟨aZ,hlim,hab⟩ := exchange_data hA hj hc he
  refine ⟨aZ,hlim,hab,?_⟩
  intro η hη
  have hR : 0 < R := polaronR_pos d (by positivity)
  have heq : R^(-d.toReal) = (R^d.toNat)⁻¹ := by
    rw [Real.rpow_neg hR.le,← dim_cast,Real.rpow_natCast]
  filter_upwards [Spin.exchangeZ hA hj hr hlim η hη] with L h
  intro inst ht g hg I ψ hp hψ h1
  have hb := h ht I ψ hp hψ h1
  rw [heq] at hb
  rw [local_exchange hp hg,vol,vol,vol,Finset.card_univ,card_site]
  simp only [R,div_eq_mul_inv,torusSites] at hb ⊢
  linarith only [hb]

end FixedU
