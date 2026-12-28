-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.ComplexGain
public import WeakExchange.ExteriorMany
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb.ZCase
open CellSurface Exterior HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : CWave d L}

/-- On the enlarged three-cube and the surrounding cell radius there is still a
gap of at least q/2 to the hot core. The five-cube alone would be too large. -/
lemma boundary_kept (D : Grid d L q) (hr : 10 ≤ r) (h42 : 42*w*R ≤ (q:ℝ))
    {a : Sites d L} (ha : a ∈ collarBoundary d q (outerRegion d L q u r))
    {x : Sites d L} (hx : x ∈ Outside.lossRegion d L q R w a) :
    psiHot q (hotCore d L q M R C₂ u f r) x = 1 := by
  let U := hotCore d L q M R C₂ u f r
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  obtain ⟨c,hc,hyc⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hcc,hca⟩ := Finset.mem_filter.mp hc
  have hfar : U = ∅ ∨ q ≤ 2 * Whitney.torusDist U x := by
    by_cases he : U = ∅
    · exact .inl he
    right
    by_contra! hlt
    obtain ⟨z,hz,hxz⟩ := Whitney.exists_mem_torusDist (Finset.nonempty_iff_ne_empty.mpr he) x
    have hyx : 2*torusMaxDist y x ≤ q := by
      rw [Whitney.torusMaxDist_comm]
      exact_mod_cast (by linarith : 2*(torusMaxDist x y:ℝ) ≤ q)
    have hzy : torusMaxDist z y ≤ 1*q := by
      rw [Whitney.torusMaxDist_comm]
      have := Whitney.torusMaxDist_triangle y x z
      omega
    obtain ⟨Q,hQ,hz5⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨b,hb,hzb⟩ := Finset.mem_biUnion.mp hz5
    have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
    have hbc := Absorb.neighborhood_subset_corners D.divides hQc hb
    have hbc' := torusMaxDist_corners_le_of_mem_cube D.positive D.divides hbc hcc hzb hyc hzy
    have hbQ := (Absorb.mem_neighborhood_iff D.positive D.divides hQc hbc).mp hb
    rw [Whitney.torusMaxDist_comm] at hbQ
    have h0 : withinDist d L q u (r - 8) Q := (Finset.mem_filter.mp hQ).2
    have h1 := withinDist_step (by simpa using hca : torusMaxDist c a ≤ 1*q)
      (withinDist_step hbc' (withinDist_step hbQ h0))
    exact (collarBoundary_outerRegion_dist D.positive D.divides u (by omega) ha).2
      (withinDist_mono (by omega : r-8+2+1+1 ≤ r-4) h1)
  exact (congrArg Real.cos (hotAngle_eq_zero_of_far D.positive hfar)).trans Real.cos_zero

lemma boundary_invariant (D : Grid d L q) (hr : 10 ≤ r)
    (hR : 0 < R) (hw : 0 < w) (h42 : 42*w*R ≤ (q:ℝ))
    {a : Sites d L} (ha : a ∈ collarBoundary d q (outerRegion d L q u r))
    (K : Cells d L R w) (W : Window) (η : ℝ) (p : Pair d L) :
    let U := hotCore d L q M R C₂ u f r
    cubeOcc (kept q U p) D R a = cubeOcc p D R a ∧
      K.charge W η C₂ q (kept q U p) a = K.charge W η C₂ q p a := by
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
    refine congrArg₂ (· + ·) ?_ (congrArg (fun z => max 0 (z - C₂ * ((q:ℝ)/R)^d.toNat)) (hq he W R))
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨htr,hb⟩ := hbad (Outside.cells_large_subset_thicken hw hR K hz) R η
    by_cases h : p.bad R η (K.large z)
    · rw [ite_eq_left (hb.mpr h),ite_eq_left h,htr]
    · rw [ite_eq_right (mt hb.mp h),ite_eq_right h]

variable {ι : Type} [Fintype ι] {ν : Law ι} {p t : ι → Pair d L}
  {β : Sites d L → ℝ} {J b η e₁ e₂ : ℝ}

lemma lower_threshold (D : Grid d L q) (K : Cells d L R w) (hR : 0 < R)
    (h : ComplexSpinLaw D (fun _ => K) J b η (C₂+1) 1 e₁ e₂ M u f β ν p t) :
    ComplexSpinLaw D (fun _ => K) J b η C₂ 1 e₁ e₂ M u f β ν p t := by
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
theorem price_from_replacement (d : Dim) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ {ι : Type} [Fintype ι] {L q M r : ℕ} [NeZero L] (D : Grid d L q)
      {R w J b μ η C₁ C₂ Cw ε ξ e₁ e₂ : ℝ} {u : Sites d L → Kind} {f : CWave d L}
      {β : Sites d L → ℝ} {ν : Law ι} {p t : ι → Pair d L}
      (K : Cells d L R w) (W : Window) (π : Law (Region d L)),
      0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) → 0 ≤ b → 0 ≤ η → η ≤ b → e₁ ≤ b →
      0 ≤ C₁ → 0 ≤ Cw → 0 ≤ ε → 10 ≤ r → r+10 ≤ M →
      D.complexAllowed J b M u f → nsq f = 1 →
      ComplexSpinLaw D (fun _ => K) J b η (C₂+1) 1 e₁ e₂ M u f β ν p t →
      let O := outerRegion d L q u r
      let S := collarBoundary d q O
      let U := hotCore d L q M R C₂ u f r
      let P := fun i => kept q U (t i)
      let g := pairedCharge d W (fun _ => K) η C₂ q ν t β f
      (∀ i, Pair.Replacement W K μ η C₁ C₂ Cw ε ξ q O π.complRegion (P i)) →
      Price W π ν P R μ ε ξ
        (collarPayment d ((q:ℝ)/R) w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S g) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := one_collar d
  refine ⟨B,C,hB,hC,?_⟩
  intro ι _ L q M r _ D R w J b μ η C₁ C₂ Cw ε ξ e₁ e₂ u f β ν p t K W π
    hR hw h42 hb hη he hb' hC₁ hCw hε hr hrM hf hu hσ O S U P g hrep
  let γ := stateGamma d R C₂ q β f
  let s := (q:ℝ)/R
  let loss (i : ι) (a : Sites d L) := cubeOcc (p i) D R a - cubeOcc (t i) D R a
  have hw0 : 0 < w := by linarith
  have hw3 : w ≤ 3*s := by
    have h : 42*w ≤ s := (le_div_iff₀ hR).mpr h42
    linarith
  have hn (a) : 0 ≤ γ a := add_nonneg (hσ.beta_nonneg a) (le_max_left _ _)
  have heq (a) (ha : a ∈ S) (i : ι) :=
    boundary_invariant (M := M) (C₂ := C₂) (f := f) D hr hR hw0 h42 ha K W η (t i)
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
  have hmean (a) (ha : a ∈ S) (hγ : γ a < s^d.toNat) : ν.mean (fun i => loss i a) ≤ b := by
    have hc := collarBoundary_subset_corners D.divides O ha
    have hfull := full_near_collarBoundary D hr hrM hf ha (mem_neighborhood_self q 2 a)
    have hin := (collarBoundary_outerRegion_dist D.positive D.divides u (by omega) ha).1
    have ha' : a ∈ active d L q M u := mem_active_iff.mpr
      ⟨hc,by simp [hfull],withinDist_mono (by omega : r+4 ≤ M) hin⟩
    refine (hσ.outside_le a ha' ?_).trans hb'
    unfold γ stateGamma s at hγ
    rw [hu,mul_one] at hγ ⊢
    linarith [hσ.beta_nonneg a, le_max_right 0
      (fiveEnergy d R q f a - C₂ * ((q:ℝ)/R)^d.toNat)]
  obtain ⟨z,hz,_,hprice⟩ := hmain ν D K W P b μ η C₁ C₂ Cw ε ξ γ loss O π.complRegion
    hR hw hw3 hb hη he hC₁ hCw hε hn hrep hfit hmean
  have heqg (a) (ha : a ∈ S) : K.pairedCharge W ν P η C₂ q γ a = g a := by
    unfold g pairedCharge Cells.pairedCharge
    simp only [hu,mul_one]
    refine congrArg₂ (· + ·) rfl ?_
    apply congrArg ν.mean
    exact funext fun i => congrArg₂ min (heq a ha i).2 rfl
  have heqpay : collarPayment d s w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S
      (K.pairedCharge W ν P η C₂ q γ) =
      collarPayment d s w b (C₁*(1+B)) (C₁*C*3^d.toNat+Cw) S g := by
    unfold collarPayment
    rw [Finset.sum_congr rfl heqg]
  refine ⟨fun i I => z i Iᶜ,fun i _ I hI => (hz i Iᶜ (by simpa [Law.complRegion] using hI)).1,?_⟩
  rw [swap,swap ν π.complRegion] at hprice
  unfold s S collarBoundary at heqpay
  unfold neighborCover at hprice
  rw [Law.mean_complRegion,Law.mean_complRegion,heqpay,add_right_comm] at hprice
  exact hprice

lemma cap_le (W : Window) (K : Cells d L R w) {ι : Type} [Fintype ι]
    (ν : Law ι) (t : ι → Pair d L) (β : Sites d L → ℝ) (hR : 0 < R)
    (hunit : nsq f = 1) (a : Sites d L) :
    min (stateGamma d R C₂ q β f a) (((q:ℝ)/R)^d.toNat) ≤
      pairedCharge d W (fun _ => K) η C₂ q ν t β f a := by
  simp only [pairedCharge,hunit,mul_one]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (ν.nonnegative i) ?_)
  exact le_min (cells_charge_nonneg K W η C₂ q (t i) a) (by positivity)


end WeakExchange.Absorb.ZCase
