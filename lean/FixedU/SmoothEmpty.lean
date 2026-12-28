-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.FlexBeta
import all WeakExchange.ReadingMatchSurface
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open ReadingMatch
open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSitesSurf {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

lemma complexAmp_norm_sq {d : Dim} {L : ℕ} [NeZero L] (g : CWave d L) :
    (∑ i, ‖complexAmp g i‖ ^ 2) = nsq g := by
  rw [Fin.sum_univ_one, Measurement.norm_sq_eq]
  rfl

section SmoothLemma45

variable {d : Dim} {L : ℕ} [NeZero L]

/-- **Pointwise `.full`-cube occupancy inheritance for `ReadCells.setup`**:
under `D.complexAllowed J b M_kind u g` with `u a = .full`, every positive-weight outcome `σ` of
`A.setup hτ (complexAmp g)` satisfies `1 - b ≤ (fullPair σ).cubeOcc D R a`. -/
theorem complex_full_lower
    {q M_kind : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : SpinMeasurementSetup.ReadCells d L ι) {τ J b R : ℝ}
    (hτ : 0 < τ) (hJ : 0 < J) (hRJ : R = polaronR d (4 / J))
    (D : Grid d L q) {u : Sites d L → Kind} {g : CWave d L}
    (hf : D.complexAllowed J b M_kind u g) {a : Sites d L} (ha : a ∈ corners d L q)
    (hfull : u a = .full)
    {σ : (A.setup hτ (complexAmp g)).FullLabel}
    (hpos : 0 < (A.setup hτ (complexAmp g)).fullWeight σ) :
    1 - b ≤ ((A.setup hτ (complexAmp g)).fullPair σ).cubeOcc D R a := by
  have hR : 0 < R := hRJ ▸ polaronR_pos d (by positivity)
  let m_cube : ℝ := rhoStarConst d * ((q : ℝ) / R) ^ d.toNat
  have hm_pos : 0 < m_cube := Outside.cube_mass_pos D hR
  let Q : Finset (Sites d L) → Prop := fun X => (1 - b) * m_cube ≤ ∑ x ∈ X, D.χ a x ^ 2
  have hsupp0 : SuppOn (fun η => Q (holes η)) (complexAmp g (0 : Fin 1)).ofLp := by
    intro η hnotQ
    have hg0 : g η = 0 := by
      by_contra hgne
      have hfit := hf.1 η hgne a ha
      rw [hfull] at hfit
      have hocc_le : 1 - b ≤ (∑ x ∈ holes η, D.χ a x ^ 2) / m_cube := by
        simpa only [Grid.fits, Grid.occ, blockCount, width, ← hRJ] using hfit.1
      exact hnotQ ((le_div_iff₀ hm_pos).mp hocc_le)
    change (g η : ℂ) = 0
    exact hg0
  have hsupp_read :=
    Reading.readWave_suppOn_holes d τ A.P (A.windowEquiv τ σ.1) Q hsupp0
  let r0 : (A.setup hτ (complexAmp g)).κ := (0 : Fin 1)
  have hsum_kappa : ∀ f : (A.setup hτ (complexAmp g)).κ → ℝ,
      (∑ r, f r) = f r0 := fun f => by
    exact Fin.sum_univ_one f
  have hamp_zero : ∀ X : Finset (Sites d L), ¬ Q X →
      (A.setup hτ (complexAmp g)).fullAmp σ r0 X = 0 := by
    intro X hnotQ
    have hto0 : toHoleCfg X ((A.setup hτ (complexAmp g)).postRead σ.1 r0) = 0 := by
      funext τ_cfg
      unfold toHoleCfg
      by_cases h0 : ∀ z ∈ X, τ_cfg z = 0
      · rw [ite_eq_left h0, congrFun (A.postRead_eq hτ (complexAmp g) σ.1 (0 : Fin 1)) (mkTJ X τ_cfg)]
        exact hsupp_read (mkTJ X τ_cfg) (by simpa only [holes_mkTJ] using hnotQ)
      · exact ite_eq_right h0
    unfold SpinMeasurementSetup.fullAmp fullHoleAmp Body.ampl
    simp [hto0]
  have htrace_id :
      (A.setup hτ (complexAmp g)).fullWeight σ *
        (((A.setup hτ (complexAmp g)).fullPair σ).cubeOcc D R a * m_cube) =
      ∑ X : Finset (Sites d L),
        (∑ x ∈ X, D.χ a x ^ 2) * ‖(A.setup hτ (complexAmp g)).fullAmp σ r0 X‖ ^ 2 := by
    have hcm : ((A.setup hτ (complexAmp g)).fullPair σ).cubeOcc D R a * m_cube =
        ((A.setup hτ (complexAmp g)).fullPair σ).weightedTrace (fun x => D.χ a x ^ 2) :=
      div_mul_cancel₀ _ hm_pos.ne'
    rw [hcm, pair_weightedTrace_eq_sum_singleton, Finset.mul_sum]
    have hsite : ∀ x : Sites d L,
        (A.setup hτ (complexAmp g)).fullWeight σ *
          (D.χ a x ^ 2 * ((A.setup hτ (complexAmp g)).fullPair σ).localTrace {x}) =
        D.χ a x ^ 2 * ∑ X : Finset (Sites d L),
          ((X ∩ {x}).card : ℝ) * ‖(A.setup hτ (complexAmp g)).fullAmp σ r0 X‖ ^ 2 := by
      intro x
      rw [← mul_assoc, mul_comm ((A.setup hτ (complexAmp g)).fullWeight σ) (D.χ a x ^ 2), mul_assoc]
      congr 1
      have htr := holeWeight_mul_pauliPair_localTrace (stdSign (Sites d L)) Finset.univ
        ((A.setup hτ (complexAmp g)).fullSpinor σ.2) ((A.setup hτ (complexAmp g)).fullSpinor_unit σ.2)
        ((A.setup hτ (complexAmp g)).fullAmp σ) {x}
      rw [Finset.inter_univ] at htr
      exact htr.trans (hsum_kappa _)
    simp_rw [hsite, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    have hfilter : (∑ x ∈ X, D.χ a x ^ 2) =
        ∑ x : Sites d L, if x ∈ X then D.χ a x ^ 2 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hfilter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ X
    · rw [ite_eq_left hx, Finset.inter_singleton_of_mem hx, Finset.card_singleton,
        Nat.cast_one, mul_one]
    · rw [ite_eq_right hx, Finset.inter_singleton_of_notMem hx, Finset.card_empty,
        Nat.cast_zero, mul_zero]
  have hlower :
      ((1 - b) * m_cube) * (A.setup hτ (complexAmp g)).fullWeight σ ≤
      (A.setup hτ (complexAmp g)).fullWeight σ *
        (((A.setup hτ (complexAmp g)).fullPair σ).cubeOcc D R a * m_cube) := by
    rw [htrace_id]
    have hw_eq : (A.setup hτ (complexAmp g)).fullWeight σ =
        ∑ X : Finset (Sites d L), ‖(A.setup hτ (complexAmp g)).fullAmp σ r0 X‖ ^ 2 := by
      unfold SpinMeasurementSetup.fullWeight holeWeight
      exact hsum_kappa _
    rw [hw_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases hQX : Q X
    · exact mul_le_mul_of_nonneg_right hQX (sq_nonneg _)
    · rw [hamp_zero X hQX, norm_zero, sq, mul_zero, mul_zero, mul_zero]
  have h1 : (1 - b) * m_cube ≤ ((A.setup hτ (complexAmp g)).fullPair σ).cubeOcc D R a * m_cube :=
    le_of_mul_le_mul_left (by simpa only [mul_comm] using hlower) hpos
  exact le_of_mul_le_mul_right h1 hm_pos

/-- Smooth+jittered complete-partition empty-volume observable (uniform average over
`ϖ : Geometry.PartSample d.toNat L m l` at threshold `2 * η`, matching `Exterior.empty`). -/
def complexEmpty {m l : ℕ} (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (g : CWave d L) (a : Sites d L) : ℝ :=
  (∑ ϖ : Geometry.PartSample d.toNat L m l,
    ∫ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
      ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
        K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
          (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q a)
      ∂((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure) /
    (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)

lemma complexBeta_nonneg {m l : ℕ} (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (g : CWave d L) (a : Sites d L) :
    0 ≤ complexBeta hp hτ q K η g a := by
  unfold complexBeta
  refine div_nonneg (Finset.sum_nonneg fun ϖ _ => integral_nonneg fun σ => ?_)
    (Nat.cast_nonneg _)
  exact mul_nonneg (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight_nonneg σ)
    (K.rawBad_nonneg _ _ _ _)

/-- **Direct volume-capped Lemma 4.5 empty-volume estimate for the smooth+jittered measurement**:
whenever `D.complexAllowed J b M_kind u g`, `nsq g = 1`, `0 ≤ 2 * η ≤ b`, and every neighbor in
`neighborhood d q 1 a` has `u x = .full`, `complexEmpty` is bounded by `B * b * s₁^d` plus `C`
times the neighbor sum of `min (complexBeta x) (s₁^d)`. -/
theorem complexEmpty_le (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {L q m l M_kind : ℕ} [NeZero L] (hp : Geometry.ValidCellParams L m l)
        (D : Grid d L q) {R w J b τ η : ℝ} (K : Cells d L R w)
        {u : Sites d L → Kind} {g : CWave d L} (hτ : 0 < τ),
        0 < J → R = polaronR d (4 / J) → 0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → 2 * η ≤ b →
        D.complexAllowed J b M_kind u g → nsq g = 1 →
        ∀ a ∈ corners d L q, (∀ x ∈ neighborhood d q 1 a, u x = .full) →
        let s₁ := (q : ℝ) / R
        complexEmpty hp hτ q K η g a ≤
          B * b * s₁ ^ d.toNat +
            C * ∑ x ∈ neighborhood d q 1 a, min (complexBeta hp hτ q K η g x) (s₁ ^ d.toNat) := by
  obtain ⟨C_b, C_bad, hC_b, hC_bad, hdet⟩ := raw_empty_bound d
  refine ⟨C_b, max C_bad (3 ^ d.toNat), hC_b, hC_bad.trans_le (le_max_left _ _), ?_⟩
  intro L q m l M_kind _ hp D R w J b τ η K u g hτ hJ hRJ hR hw1 hw3 hb hη h2ηb hf hu a ha hfull
  let s₁ := (q : ℝ) / R
  have hH_nn : 0 ≤ s₁ ^ d.toNat := pow_nonneg (div_nonneg (Nat.cast_nonneg q) hR.le) _
  have hcard_pos : (0 : ℝ) < (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hper_part : ∀ ϖ : Geometry.PartSample d.toNat L m l,
      (∫ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
            K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q a)
          ∂((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure) ≤
        C_b * b * s₁ ^ d.toNat +
          C_bad * ∑ x ∈ neighborhood d q 1 a,
            (∫ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
              ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
                K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q x)
              ∂((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure) ∧
      (∫ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
            K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q a)
          ∂((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure) ≤
        (3 : ℝ) ^ d.toNat * s₁ ^ d.toNat := by
    intro ϖ
    have hmass1 :
        (∫ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ
          ∂((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure) = 1 :=
      (((partReadCells hp ϖ).setup hτ (complexAmp g)).integral_fullWeight.2).trans
        ((complexAmp_norm_sq g).trans hu)
    have hint_emp := integrable_fullWeight_mul_rawEmptyVolume
      ((partReadCells hp ϖ).setup hτ (complexAmp g)) hR K (2 * η) (enlarged d L q a)
    have hint_wt := ((partReadCells hp ϖ).setup hτ (complexAmp g)).integral_fullWeight.1
    have hint_bad : ∀ x : Sites d L,
        Integrable (fun σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel =>
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
            K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q x))
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure :=
      fun x => integrable_fullWeight_mul_rawBadCharge
        ((partReadCells hp ϖ).setup hτ (complexAmp g)) K (2 * η) (enlarged d L q x)
    refine ⟨?_, ?_⟩
    · have hpt_le : ∀ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
            K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q a) ≤
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ * (C_b * b * s₁ ^ d.toNat) +
            C_bad * ∑ x ∈ neighborhood d q 1 a,
              (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
                K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q x)) := by
        intro σ
        rcases (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight_nonneg σ).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul, zero_add]
          simp_rw [zero_mul]
          rw [Finset.sum_const_zero, mul_zero]
        · have hd := hdet D K (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
            (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) b (2 * η) a
            (Finset.subset_univ _) hR hw1 hw3 hb (by linarith) h2ηb ha
            (fun x hx => complex_full_lower (partReadCells hp ϖ) hτ hJ hRJ D
              hf (Absorb.neighborhood_subset_corners D.divides ha hx) (hfull x hx) hpos)
          have hmul := mul_le_mul_of_nonneg_left hd hpos.le
          refine hmul.trans_eq ?_
          rw [mul_add]
          congr 1
          rw [← mul_assoc,
            mul_comm (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ) C_bad,
            mul_assoc, Finset.mul_sum]
      have hint_rhs : Integrable (fun σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel =>
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ * (C_b * b * s₁ ^ d.toNat) +
            C_bad * ∑ x ∈ neighborhood d q 1 a,
              (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
                K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
                  (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q x)))
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure :=
        (hint_wt.mul_const _).add
          ((integrable_finsetSum _ fun x _ => hint_bad x).const_mul C_bad)
      refine (integral_mono hint_emp hint_rhs hpt_le).trans_eq ?_
      rw [integral_add (hint_wt.mul_const _)
          ((integrable_finsetSum _ fun x _ => hint_bad x).const_mul C_bad),
        integral_mul_const, hmass1, one_mul, integral_const_mul,
        integral_finsetSum _ fun x _ => hint_bad x]
    · have hpt_cap : ∀ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
            K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
              (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q a) ≤
          ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
            ((3 : ℝ) ^ d.toNat * s₁ ^ d.toNat) := fun σ =>
        mul_le_mul_of_nonneg_left
          (K.rawEmpty_three hR D (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
            (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) ha)
          (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight_nonneg σ)
      refine (integral_mono hint_emp (hint_wt.mul_const _) hpt_cap).trans_eq ?_
      rw [integral_mul_const, hmass1, one_mul]
  have huncapped :
      complexEmpty hp hτ q K η g a ≤
        C_b * b * s₁ ^ d.toNat +
          C_bad * ∑ x ∈ neighborhood d q 1 a, complexBeta hp hτ q K η g x := by
    unfold complexEmpty complexBeta
    have hnum :
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          ∫ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
            ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
              K.rawEmptyVolume (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
                (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q a)
            ∂((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure) ≤
        (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) * (C_b * b * s₁ ^ d.toNat) +
          C_bad * ∑ x ∈ neighborhood d q 1 a,
            ∑ ϖ : Geometry.PartSample d.toNat L m l,
              ∫ σ : ((partReadCells hp ϖ).setup hτ (complexAmp g)).FullLabel,
                ((partReadCells hp ϖ).setup hτ (complexAmp g)).fullWeight σ *
                  K.rawBadCharge (2 * η) (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullPair σ)
                    (((partReadCells hp ϖ).setup hτ (complexAmp g)).fullOmega σ.1) (enlarged d L q x)
                ∂((partReadCells hp ϖ).setup hτ (complexAmp g)).fullMeasure := by
      refine (Finset.sum_le_sum fun ϖ _ => (hper_part ϖ).1).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_comm]
    have hdiv := div_le_div_of_nonneg_right hnum hcard_pos.le
    refine hdiv.trans_eq ?_
    rw [add_div, mul_div_cancel_left₀ _ hcard_pos.ne', mul_div_assoc]
    congr 2
    exact Finset.sum_div _ _ _
  have hmax : complexEmpty hp hτ q K η g a ≤ (3 : ℝ) ^ d.toNat * s₁ ^ d.toNat := by
    unfold complexEmpty
    rw [div_le_iff₀ hcard_pos]
    refine (Finset.sum_le_sum fun ϖ _ => (hper_part ϖ).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  exact clip_price hH_nn (mul_nonneg (mul_nonneg hC_b.le hb) hH_nn) hC_bad.le
    hmax (fun x _ => complexBeta_nonneg hp hτ q K η g x) huncapped

omit [NeZero L] in
private lemma neighborhood_one_subset_two (q : ℕ) (a : Sites d L) :
    neighborhood d q 1 a ⊆ neighborhood d q 2 a := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨k, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- **Specialization of `complexEmpty_le` to `collarBoundary d q (Absorb.outerRegion d L q u r)`**
(and in particular every `a ∈ surfaceCubes d q (Absorb.outerRegion d L q u r)` when `10 ≤ r` and
`r + 10 ≤ M_kind`). -/
theorem complexEmpty_collarBoundary_le (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {L q m l M_kind r : ℕ} [NeZero L] (hp : Geometry.ValidCellParams L m l)
        (D : Grid d L q) {R w J b τ η : ℝ} (K : Cells d L R w)
        {u : Sites d L → Kind} {g : CWave d L} (hτ : 0 < τ),
        0 < J → R = polaronR d (4 / J) → 0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → 2 * η ≤ b →
        10 ≤ r → r + 10 ≤ M_kind →
        D.complexAllowed J b M_kind u g → nsq g = 1 →
        ∀ a ∈ Absorb.collarBoundary d q (Absorb.outerRegion d L q u r),
        let s₁ := (q : ℝ) / R
        complexEmpty hp hτ q K η g a ≤
          B * b * s₁ ^ d.toNat +
            C * ∑ x ∈ neighborhood d q 1 a, min (complexBeta hp hτ q K η g x) (s₁ ^ d.toNat) := by
  obtain ⟨B, C, hB, hC, hmain⟩ := complexEmpty_le d
  refine ⟨B, C, hB, hC, ?_⟩
  intro L q m l M_kind r _ hp D R w J b τ η K u g hτ hJ hRJ hR hw1 hw3 hb hη h2ηb hr hrM hf hu a ha
  exact hmain hp D K hτ hJ hRJ hR hw1 hw3 hb hη h2ηb hf hu
    a (Absorb.collarBoundary_subset_corners D.divides _ ha)
    (fun x hx => Absorb.ZCase.full_near_collarBoundary D hr hrM hf ha (neighborhood_one_subset_two q a hx))

end SmoothLemma45

end WeakExchange.Flex
