-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.ComplexOne
public import FixedU.PlanarAbsorb
public import WeakExchange.ExteriorMany
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb.ZCase
open CellSurface Exterior HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : CWave d L}

lemma boundary_nine (D : Grid d L q) (hr : 10 ≤ r)
    (hR : 0 < R) (hw : 0 < w) (h42 : 42*w*R ≤ (q:ℝ))
    {a : Sites d L} (ha : a ∈ collarBoundary d q (outerRegion d L q u r))
    (K : Cells d L R w) (W : Window) (η : ℝ) (p : Pair d L) :
    let U := hotCore d L q M R C₂ u f r
    cubeOcc (kept q U p) D R a = cubeOcc p D R a ∧
      K.charge W η (9*C₂) q (kept q U p) a = K.charge W η (9*C₂) q p a := by
  classical
  intro U
  let B := Outside.lossRegion d L q R w a
  have he : enlarged d L q a ⊆ B := Crude.self_subset_thicken (by positivity) _
  have hc := collarBoundary_subset_corners D.divides _ ha
  have hψ (x) (hx : x ∈ B) : psiHot q U x = 1 := boundary_kept D hr h42 ha hx
  have hΓ (x) (hx : x ∈ B) (y) (hy : y ∈ B) (i j : Fin 2) :
      (kept q U p).Γ (x,i) (y,j) = p.Γ (x,i) (y,j) := by
    rw [kept,scalePair_Γ]
    simp [hψ x hx,hψ y hy]
  have hΩ (x) (_hx : x ∈ B) :
      (x ∈ (kept q U p).Ω ↔ x ∈ p.Ω) ∧ (kept q U p).χ x = p.χ x := ⟨Iff.rfl,rfl⟩
  generalize kept q U p = p' at hΓ hΩ ⊢
  obtain ⟨ht,hbad,hq⟩ := pair_eq_on_region_invariants hΩ hΓ
  constructor
  · unfold cubeOcc
    apply congrArg (· / _)
    refine ht fun x hn => he ?_
    obtain ⟨y,hy,hxy⟩ := D.support a hc x (fun h => hn (by simp [h]))
    have hx := Whitney.mem_cube_cornerOf D.positive x
    have hxc := Whitney.cornerOf_mem_corners (q := q) x
    have hd := torusMaxDist_corners_le_of_mem_cube D.positive D.divides
      (m := 1) hxc hc hx hy (by omega)
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨hxc,by simpa using hd⟩,hx⟩
  · unfold Cells.charge Cells.badCharge
    dsimp only
    refine congrArg₂ (· + ·) ?_ (congrArg (fun z => max 0 (z - 9*C₂ * ((q:ℝ)/R)^d.toNat)) (hq he W R))
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨htr,hb⟩ := hbad (Outside.cells_large_subset_thicken hw hR K hz) R η
    by_cases h : p.bad R η (K.large z)
    · rw [ite_eq_left (hb.mpr h),ite_eq_left h,htr]
    · rw [ite_eq_right (mt hb.mp h),ite_eq_right h]

variable {ι : Type} [Fintype ι] {ν : Law ι} {p t : ι → Pair d L}
  {β : Sites d L → ℝ} {J b η e₁ e₂ : ℝ}

lemma threshold_two (D : Grid d L q) (K : Cells d L R w) (hR : 0 < R)
    (h : ComplexSpinLaw D (fun _ => K) J b η (C₂+1) 2 e₁ e₂ M u f β ν p t) :
    ComplexSpinLaw D (fun _ => K) J b η C₂ 2 e₁ e₂ M u f β ν p t := by
  have hle : C₂ * ((q:ℝ)/R)^d.toNat * nsq f ≤
      (C₂+1) * ((q:ℝ)/R)^d.toNat * nsq f :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)) (nsq_nonneg _)
  exact ⟨h.beta_nonneg,h.raw_fits,h.mean_occ_le,h.trunc_le_raw,
    fun a ha hk => h.outside_le a ha (hk.trans hle),
    fun a ha hk => h.beta_le a ha (hk.trans hle)⟩

set_option maxHeartbeats 800000 in
/-- The extra unit of energy threshold accounts for an uncapped state charge.
Occupancy is compared before hot truncation and the final price uses the
original truncated pair, as required by Step 2. -/
theorem price_planar :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {ι : Type} [Fintype ι] {L q M r : ℕ} [NeZero L] (D : Grid .d2 L q)
      {R w J b μ η C₁ C₂ Cw ε ξ e₁ e₂ : ℝ} {u : Sites .d2 L → Kind} {f : CWave .d2 L}
      {β Dpos : Sites .d2 L → ℝ} {ν : Law ι} {p t : ι → Pair .d2 L}
      (K : Cells .d2 L R w) (W : Window) (π : Law (Region .d2 L)),
      0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) → 0 ≤ b → 0 ≤ η → η ≤ b → e₁ ≤ b →
      0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → 10 ≤ r → r+10 ≤ M →
      D.complexAllowed J b M u f → nsq f = 1 → (∀ a, 0 ≤ Dpos a) →
      ComplexSpinLaw D (fun _ => K) J b η (C₂+1) 2 e₁ e₂ M u f β ν p t →
      let O := outerRegion .d2 L q u r
      let S := collarBoundary .d2 q O
      let U := hotCore .d2 L q M R C₂ u f r
      let P := fun i => kept q U (t i)
      let g := pairedCharge2D W (fun _ => K) η C₂ q ν t β Dpos f
      (∀ i, Pair.Replacement W K μ η C₁ (9*C₂) Cw ε ξ q O π.complRegion (P i)) →
      Price W π ν P R μ ε ξ
        (collarPayment .d2 ((q:ℝ)/R) w b (C₁*(1+B)) (C₁*C*3^Dim.d2.toNat+Cw) S g) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := one_collar .d2
  refine ⟨B,C,hB,hC,?_⟩
  intro ι _ L q M r _ D R w J b μ η C₁ C₂ Cw ε ξ e₁ e₂ u f β Dpos ν p t K W π
    hR hw h42 hb hη he hb' hC₁ hCw hε hr hrM hf hu hd hσ O S U P g hrep
  let γ := fun a => stateGamma .d2 R C₂ q β f a + Dpos a
  let s := (q:ℝ)/R
  let loss (i : ι) (a : Sites .d2 L) := cubeOcc (p i) D R a - cubeOcc (t i) D R a
  have hw0 : 0 < w := by linarith
  have hw3 : w ≤ 3*s := by
    have h : 42*w ≤ s := (le_div_iff₀ hR).mpr h42
    linarith
  have hn (a) : 0 ≤ γ a  := add_nonneg (add_nonneg (hσ.beta_nonneg a) (le_max_left _ _)) (hd a)
  have heq (a) (ha : a ∈ S) (i : ι) :=
    boundary_nine (M := M) (C₂ := C₂) (f := f) D hr hR hw0 h42 ha K W η (t i)
  have hfit (i) (hi : 0 < ν.weight i) (a) (ha : a ∈ S) :
      0 ≤ loss i a ∧ 1-b-loss i a ≤ (P i).cubeOcc D R a := by
    have hc := collarBoundary_subset_corners D.divides O ha
    have hfull := full_near_collarBoundary D hr hrM hf ha (mem_neighborhood_self q 2 a)
    have hraw := hσ.raw_fits i hi a hc
    rw [hfull] at hraw
    refine ⟨sub_nonneg.mpr (hσ.trunc_le_raw i hi a hc).1,?_⟩
    change 1-b-(cubeOcc (p i) D R a - cubeOcc (t i) D R a) ≤ cubeOcc (P i) D R a
    have heq' : cubeOcc (P i) D R a = cubeOcc (t i) D R a := (heq a ha i).1
    rw [heq']
    have : 1-b ≤ cubeOcc (p i) D R a := hraw.1
    linarith
  have hmean (a) (ha : a ∈ S) (hγ : γ a < s^Dim.d2.toNat) : ν.mean (fun i => loss i a) ≤ b := by
    have hc := collarBoundary_subset_corners D.divides O ha
    have hfull := full_near_collarBoundary D hr hrM hf ha (mem_neighborhood_self q 2 a)
    have hin := (collarBoundary_outerRegion_dist D.positive D.divides u (by omega) ha).1
    have ha' : a ∈ active .d2 L q M u := mem_active_iff.mpr
      ⟨hc,by simp [hfull],withinDist_mono (by omega : r+4 ≤ M) hin⟩
    refine (hσ.outside_le a ha' ?_).trans hb'
    unfold γ stateGamma s at hγ
    rw [hu,mul_one] at hγ ⊢
    linarith [hd a, hσ.beta_nonneg a, le_max_right 0
      (fiveEnergy .d2 R q f a - C₂ * ((q:ℝ)/R)^Dim.d2.toNat)]
  obtain ⟨z,hz,_,hprice⟩ := hmain ν D K W P b μ η C₁ (9*C₂) Cw ε ξ γ loss O π.complRegion
    hR hw hw3 hb hη he hC₁ hCw hε hn hrep hfit hmean
  have heqg (a) (ha : a ∈ S) : K.pairedCharge W ν P η (9*C₂) q γ a = g a := by
    unfold g pairedCharge2D Cells.pairedCharge
    simp only [hu,mul_one]
    refine congrArg₂ (· + ·) rfl ?_
    apply congrArg ν.mean
    exact funext fun i => congrArg₂ min (heq a ha i).2 rfl
  have heqpay : collarPayment .d2 s w b (C₁*(1+B)) (C₁*C*3^Dim.d2.toNat+Cw) S
      (K.pairedCharge W ν P η (9*C₂) q γ) =
      collarPayment .d2 s w b (C₁*(1+B)) (C₁*C*3^Dim.d2.toNat+Cw) S g := by
    unfold collarPayment
    rw [Finset.sum_congr rfl heqg]
  refine ⟨fun i I => z i Iᶜ,fun i _ I hI => (hz i Iᶜ (by simpa [Law.complRegion] using hI)).1,?_⟩
  rw [swap,swap ν π.complRegion] at hprice
  unfold s S collarBoundary at heqpay
  unfold neighborCover at hprice
  rw [Law.mean_complRegion,Law.mean_complRegion,heqpay,add_right_comm] at hprice
  exact hprice

lemma planar_cap_le {f : CWave .d2 L} (W : Window) (K : Cells .d2 L R w) {ι : Type} [Fintype ι]
    (ν : Law ι) (t : ι → Pair .d2 L) (β Dpos : Sites .d2 L → ℝ) (hR : 0 < R)
    (hunit : nsq f = 1) (a : Sites .d2 L) :
    min (stateGamma .d2 R C₂ q β f a + Dpos a) (((q:ℝ)/R)^Dim.d2.toNat) ≤
      pairedCharge2D W (fun _ => K) η C₂ q ν t β Dpos f a := by
  simp only [pairedCharge2D,hunit,mul_one]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (ν.nonnegative i) ?_)
  exact le_min (cells_charge_nonneg K W η (9*C₂) q (t i) a) (by positivity)


end WeakExchange.Absorb.ZCase
