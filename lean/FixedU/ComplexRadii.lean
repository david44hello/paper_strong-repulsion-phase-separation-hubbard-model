-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The Radii estimates for complex amplitudes.
module

public import FixedU.ComplexCounts
public import WeakExchange.AbsorbRadii
import all WeakExchange.AbsorbRadii
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder


namespace Absorb.ZCase
variable {d : Dim} {L q : ℕ} [NeZero L]

/-- **Step 3, first price bound**: expected boundary size `𝔼_r[#∂𝒪_r · ‖f‖²] ≤ 61450 · Pay`. -/
theorem mean_collarBoundary_mul_nsq_le (D : Grid d L q) {J : ℝ} (hJ : 0 < J)
    (u : Sites d L → Kind) (f : CWave d L) {M : ℕ} (hM : 20 ≤ M) :
    (radiusLaw M hM).mean
      (fun r => ((collarBoundary d q (outerRegion d L q u r.1)).card : ℝ) * nsq f) ≤
      61450 * D.complexPayment J u f := by
  have heach : ∀ r : Radii M, 0 < (radiusLaw M hM).weight r →
      ((collarBoundary d q (outerRegion d L q u r.1)).card : ℝ) * nsq f ≤
        ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat * D.complexPayment J u f := by
    intro r _
    have hr10 : 10 ≤ r.1 := (Finset.mem_Icc.mp r.2).1
    exact collarBoundary_card_mul_nsq_le D hJ u f (by omega : 4 ≤ r.1)
  refine ((radiusLaw M hM).mean_le heach).trans ?_
  have hsc : (radiusLaw M hM).mean
      (fun r => ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat * D.complexPayment J u f) =
      (radiusLaw M hM).mean (fun r => ((2 : ℝ) * (r.1 : ℕ) + 9) ^ d.toNat) *
        D.complexPayment J u f := by
    simp_rw [mul_comm _ (D.complexPayment J u f)]
    rw [Law.mean_scale, mul_comm]
  rw [hsc]
  exact mul_le_mul_of_nonneg_right (radiusLaw_mean_poly_le d hM) (D.complexPayment_nonneg hJ u f)

/-- **Step 3, dyadic collar charge absorption**: when `147456 * Cw ≤ cw_eff * s₁`,
the expected boundary charge `𝔼_r[(Cw / s₁) ∑_{Q ∈ ∂𝒪_r} g(Q)]` is absorbed by the
expected interior gain `𝔼_r[cw_eff ∑_{Q ∈ collar(M), dist(Q) ≤ r - 9} g(Q)]` plus the
exponentially small outer tail `(147456 * 2^19 * Cw * (2M + 1)^d * (1/2)^M) s₁^(d-1) Pay`. -/
theorem mean_collarBoundary_charge_absorb (D : Grid d L q) {J Cw cw_eff : ℝ}
    (hJ : 0 < J) (hCw : 0 ≤ Cw) (hcw : 0 ≤ cw_eff)
    (u : Sites d L → Kind) (f : CWave d L)
    {M : ℕ} (hM : 20 ≤ M)
    (g : Sites d L → ℝ) (hg_nn : ∀ a, 0 ≤ g a)
    (hg_cap : ∀ a ∈ collar d L q M u, g a ≤ 2 * width d J q ^ d.toNat * nsq f)
    (habsorb : 147456 * Cw ≤ cw_eff * width d J q) :
    let s₁ := width d J q
    (radiusLaw M hM).mean
      (fun r => (Cw / s₁) * ∑ Q ∈ collarBoundary d q (outerRegion d L q u r.1), g Q) ≤
    (radiusLaw M hM).mean
      (fun r => cw_eff * ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r.1 - 9)), g Q) +
    (147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M) *
      (s₁ ^ (d.toNat - 1) * D.complexPayment J u f) := by
  intro s₁
  have hs₁ : 0 < s₁ := by
    have := D.positive
    have := polaronR_pos d (show 0 < 4 / J by positivity)
    dsimp only [s₁, width]; positivity
  set π := radiusLaw M hM
  set F := collar d L q M u
  have hsub_r : ∀ r : Radii M, collarBoundary d q (outerRegion d L q u r.1) ⊆ F := by
    intro r Q hQ
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    have h1 := collarBoundary_subset_collar D.positive D.divides u (by omega : 4 ≤ r.1) hQ
    obtain ⟨hQc, hrich, hwd⟩ := mem_collar_iff.mp h1
    exact mem_collar_iff.mpr ⟨hQc, hrich, withinDist_mono (by omega : r.1 + 4 ≤ M) hwd⟩
  have hlhs_eq : π.mean (fun r => (Cw / s₁) *
      ∑ Q ∈ collarBoundary d q (outerRegion d L q u r.1), g Q) =
      ∑ Q ∈ F, (Cw / s₁) * g Q *
        π.mean (fun r => if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) := by
    have hrew : ∀ r : Radii M,
        ∑ Q ∈ collarBoundary d q (outerRegion d L q u r.1), g Q =
        ∑ Q ∈ F, g Q * (if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) := by
      intro r
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1
      ext Q
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hsub_r r h, h⟩, And.right⟩
    simp_rw [hrew, Law.mean_scale, Law.mean_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Law.mean_scale]
    ring
  have hrhs_eq : π.mean (fun r => cw_eff *
      ∑ Q ∈ F.filter (withinDist d L q u (r.1 - 9)), g Q) =
      ∑ Q ∈ F, cw_eff * g Q *
        π.mean (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) := by
    have hrew : ∀ r : Radii M,
        ∑ Q ∈ F.filter (withinDist d L q u (r.1 - 9)), g Q =
        ∑ Q ∈ F, g Q * (if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) := by
      intro r
      simp [Finset.sum_filter, mul_ite]
    simp_rw [hrew, Law.mean_scale, Law.mean_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Law.mean_scale]
    ring
  rw [hlhs_eq, hrhs_eq]
  have hCw_s : 147456 * (Cw / s₁) ≤ cw_eff := by
    rw [← mul_div_assoc, div_le_iff₀ hs₁]
    exact habsorb
  have hsplit : ∀ Q ∈ F,
      (Cw / s₁) * g Q *
        π.mean (fun r => if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) ≤
      cw_eff * g Q *
        π.mean (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) +
      (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) * nsq f := by
    intro Q hQF
    have hprob_le := mean_mem_collarBoundary_le D.positive D.divides u hM Q
    set k := cubeDist d L q u M Q
    have hstep1 : (Cw / s₁) * g Q *
        π.mean (fun r => if Q ∈ collarBoundary d q (outerRegion d L q u r.1) then (1 : ℝ) else 0) ≤
        (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k := by
      have hm := mul_le_mul_of_nonneg_left hprob_le (mul_nonneg (div_nonneg hCw hs₁.le) (hg_nn Q))
      linarith [show (Cw / s₁) * g Q * (147456 * (1 / 2 : ℝ) ^ k) =
        (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k by ring]
    by_cases hk : k ≤ M - 19
    · have hprob_ge := mean_withinDist_sub_nine_ge u hM hQF hk
      have h1 : (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k ≤
          cw_eff * g Q * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCw_s (hg_nn Q)) (by positivity)
      have h2 : cw_eff * g Q * (1 / 2 : ℝ) ^ k ≤
          cw_eff * g Q *
            π.mean (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hprob_ge (mul_nonneg hcw (hg_nn Q))
      have htail_nn : 0 ≤ (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M *
          s₁ ^ (d.toNat - 1)) * nsq f := by
        have := nsq_nonneg f; positivity
      linarith
    · have hk_ge : M - 18 ≤ k := by omega
      have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (M - 18) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
      have hshift : (1 / 2 : ℝ) ^ (M - 18) = (2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ M := by
        have hM_eq : M = (M - 18) + 18 := by omega
        conv_rhs => rw [hM_eq, pow_add]
        norm_num
        ring
      have hgain_nn : 0 ≤ cw_eff * g Q *
          π.mean (fun r => if withinDist d L q u (r.1 - 9) Q then (1 : ℝ) else 0) := by
        refine mul_nonneg (mul_nonneg hcw (hg_nn Q)) (Finset.sum_nonneg fun r _ => ?_)
        refine mul_nonneg (π.nonnegative r) ?_
        dsimp only
        split_ifs <;> norm_num
      have hs_pow : s₁ ^ d.toNat = s₁ * s₁ ^ (d.toNat - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by cases d <;> decide)]
      have hgQ := hg_cap Q hQF
      have hbound : (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k ≤
          (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) * nsq f := by
        calc
          (147456 * (Cw / s₁)) * g Q * (1 / 2 : ℝ) ^ k
            ≤ (147456 * (Cw / s₁)) * (2 * s₁ ^ d.toNat * nsq f) * ((2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ M) := by
              have ha := mul_le_mul hgQ (hpow.trans_eq hshift) (by positivity)
                (by have := nsq_nonneg f; positivity)
              have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 147456 * (Cw / s₁))
              linarith
          _ = (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) * nsq f := by
              rw [hs_pow]; field_simp [hs₁.ne']
      linarith
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have hF_le := collar_card_mul_nsq_le D hJ u f M
  have hcoeff : 0 ≤ 147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1) := by
    positivity
  calc
    (F.card : ℝ) * ((147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) * nsq f)
      = (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) *
          ((F.card : ℝ) * nsq f) := by ring
    _ ≤ (147456 * (2 : ℝ) ^ 19 * Cw * (1 / 2 : ℝ) ^ M * s₁ ^ (d.toNat - 1)) *
          (((2 : ℝ) * M + 1) ^ d.toNat * D.complexPayment J u f) :=
        mul_le_mul_of_nonneg_left hF_le hcoeff
    _ = (147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M) *
          (s₁ ^ (d.toNat - 1) * D.complexPayment J u f) := by ring

end Absorb.ZCase
end WeakExchange
