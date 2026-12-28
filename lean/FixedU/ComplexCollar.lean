-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The  estimates for complex amplitudes.
module

public import FixedU.ComplexGain
public import FixedU.ComplexRadii
public import WeakExchange.Absorb
import all WeakExchange.Absorb
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder


namespace Absorb.ZCase
section Step1RandomCollar

variable {d : Dim} {L q : ℕ} [NeZero L]

private lemma pair_q_nonneg (p : Pair d L) (W : Window) (R : ℝ) (Y : Region d L) :
    0 ≤ p.q W R Y := by
  unfold Pair.q
  refine Finset.sum_nonneg fun dir _ => ?_
  unfold HubbardFerro.scaleAvg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  unfold Pair.shifted
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)
  dsimp only
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

/-- Surface-gradient cube-weight bound: since every cube in `∂𝒪_r` is `.full` (`u Q = .full`),
any subset `S_φ ⊆ ∂𝒪_r` satisfies `cubeWeight D J f S_φ ≤ 4 · #∂𝒪_r · nsq f` (`b ≤ 1`). -/
lemma cubeWeight_subset_collarBoundary_le (D : Grid d L q)
    {J b : ℝ} (hJ : 0 < J) (hb1 : b ≤ 1) {M r : ℕ} (hr10 : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites d L → Kind} {f : CWave d L} (hf : D.complexAllowed J b M u f)
    {S_φ : Finset (Sites d L)}
    (hS : S_φ ⊆ collarBoundary d q (outerRegion d L q u r)) :
    cubeWeight D J f S_φ ≤
      4 * ((collarBoundary d q (outerRegion d L q u r)).card : ℝ) * nsq f := by
  have hmono := cubeWeight_mono D hJ f hS
  refine hmono.trans ?_
  set B_r := collarBoundary d q (outerRegion d L q u r)
  have heach : ∀ a ∈ B_r,
      nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤ 4 * nsq f := by
    intro a ha
    have hua : u a = .full :=
      full_near_collarBoundary D hr10 hrM hf ha (mem_neighborhood_self q 2 a)
    have hac : a ∈ corners d L q :=
      (Finset.mem_filter.mp (collarBoundary_subset_collar D.positive D.divides u
        (by omega : 4 ≤ r) ha)).1
    have hocc_le : ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤ 3 * nsq f := by
      unfold nsq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ => ?_
      by_cases h0 : f ξ = 0
      · simp [h0]
      · have hfit := hf.1 ξ h0 a hac
        rw [hua] at hfit
        have h3 : D.occ J a (holes ξ) ≤ 3 := hfit.2.trans (by linarith only [hb1])
        have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖f ξ‖)
        linarith only [hm]
    linarith only [hocc_le]
  calc
    cubeWeight D J f B_r
      ≤ ∑ _a ∈ B_r, (4 * nsq f) := Finset.sum_le_sum heach
    _ = 4 * (B_r.card : ℝ) * nsq f := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Per-radius collar package encoding the exact Section 4.4 and Section 5 finite inequalities
on `𝒪_r = outerRegion d L q u r` for a unit-norm leaf state `f`.
The two collar bounds each receive half the combined constant `Cw` and may both use
the full paired charge, including the high-kinetic state contribution. -/
structure RadiusCollarInput {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    (J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 δ ε_star ξ_glue ξ_red ξ_one : ℝ)
    (M r : ℕ)
    (u : Sites d L → Kind) (f : CWave d L) (β : Sites d L → ℝ)
    (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair d L)
    (π_I : Law (Region d L)) (p_rep : ι_σ → Region d L → Pair d L)
    (inside outside target : ℝ) : Prop where
  cut : inside + outside - π_I.mean (fun I => (boundary d L I).card * nsq f / R ^ d.toNat) ≤ target
  surface_law : SurfaceLaw d R w A q (outerRegion d L q u r) π_I
  interior_loc : ∀ I, 0 < π_I.weight I →
    I ⊆ thicken d (2 * (q : ℝ)) (outerRegion d L q u r)
  prop_glue :
    let O_r := outerRegion d L q u r;
    let B_r := collarBoundary d q O_r;
    let s₁ := (q : ℝ) / R;
    -(R ^ 2 * R ^ d.toNat * p_site) * vol d R O_r -
      C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * ((B_r.card : ℝ) * nsq f) -
      (Cw / 2 / s₁) * (∑ Q ∈ B_r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) -
      ξ_glue * vol d R (Finset.univ : Region d L) ≤
    inside
  prop_reduction :
    ∃ (S_φ S_ψ : Finset (Sites d L)),
      S_φ ⊆ collarBoundary d q (outerRegion d L q u r) ∧
      S_ψ ⊆ hotZone d L q M R C₂ u f r ∧
      let Ur := hotCore d L q M R C₂ u f r
      let ψ_r := psiHot q Ur
      let ψt_r := psiTildeHot q Ur
      let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x
      let s₁ := (q : ℝ) / R
      π_I.mean (fun I => π_σ.mean (fun σ =>
          (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
        weightedKinetic d R ψt_r f -
        (R ^ 2 * m) * weightedOccupation ψt_r f -
        C_red1 * δ * s₁ ^ d.toNat * cubeWeight D J f (active d L q M u) -
        C_red2 * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_φ -
        C_red2 * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ -
        ξ_red * vol d R (Finset.univ : Region d L) ≤
      outside
  prop_one_preserves :
    ∀ σ, 0 < π_σ.weight σ → ∀ I, 0 < π_I.weight I →
      Pair.preserves R
        (scalePair (p_trunc σ) (psiHot q (hotCore d L q M R C₂ u f r))
          (fun x => psiHot_mem_Icc q _ x))
        (p_rep σ I) Iᶜ
  prop_one_excess :
    let O_r := outerRegion d L q u r
    let B_r := collarBoundary d q O_r
    let Ur := hotCore d L q M R C₂ u f r
    let ψ_r := psiHot q Ur
    let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x
    let s₁ := (q : ℝ) / R
    π_I.mean (fun I => π_σ.mean (fun σ => (p_rep σ I).excess W R μ Finset.univ)) ≤
      π_I.mean (fun I => π_σ.mean (fun σ =>
        (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
        ε_star * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
      C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * ((B_r.card : ℝ) * nsq f) +
      (Cw / 2 / s₁) * (∑ Q ∈ B_r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) +
      ξ_one * vol d R (Finset.univ : Region d L)

/-- **Step 1 of Section 6 (Equation (6.3), `step1_random_collar`)**:
Averaging Equation (4.9), Proposition 5.1, Proposition 4.6, Proposition 5.2, and the hot-cube
excess inequality `(6.2)` over `r ~ radiusLaw M hM` (`20 ≤ M`) produces the exact random-collar
lower bound `(6.3)` on the full perturbed energy. -/
theorem step1_random_collar {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    {J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 c_hot δ ε_star ξ_glue ξ_red ξ_one : ℝ}
    {M : ℕ} (hM : 20 ≤ M)
    (hJ : 0 < J) (hR_eq : R = polaronR d (4 / J))
    (hR : 0 < R) (hw : 0 < w) (hA : 0 ≤ A)
    (hb_pos : 0 < b) (hb1 : b ≤ 1) (hp_nn : 0 ≤ p_site)
    (hC₁ : 0 ≤ C₁) (hCw : 0 ≤ Cw) (hCred2 : 0 ≤ C_red2)
    (hδ_nn : 0 ≤ δ) (hδ_le1 : δ ≤ 1) (hε_star : (1 - δ) * ε_star ≤ δ / 4)
    (hξ_one : 0 ≤ ξ_one)
    (hs₁_ge1 : 1 ≤ width d J q)
    {u : Sites d L → Kind} {f : CWave d L}
    (hf : D.complexAllowed J b M u f)
    {β : Sites d L → ℝ} {π_σ : Law ι_σ} {p_trunc : ι_σ → Pair d L}
    (hβ : ∀ a, 0 ≤ β a)
    {π_I : Radii M → Law (Region d L)}
    {p_rep : Radii M → ι_σ → Region d L → Pair d L}
    {G H : Radii M → ℝ} {target : ℝ}
    (hcol : ∀ r : Radii M,
      RadiusCollarInput D W K J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 δ ε_star
        ξ_glue ξ_red ξ_one M r.1 u f β π_σ p_trunc (π_I r) (p_rep r) (G r) (H r) target)
    (hhot : ∀ r : Radii M, ∀ S_ψ : Finset (Sites d L),
      S_ψ ⊆ hotZone d L q M R C₂ u f r.1 →
      let Ur := hotCore d L q M R C₂ u f r.1
      c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, fiveEnergy d R q f Q ≤
        weightedKinetic d R (psiTildeHot q Ur) f -
          (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) f -
          C_red2 * width d J q ^ (d.toNat - 2) * cubeWeight D J f S_ψ) :
    let s₁ := width d J q;
    let π_r := radiusLaw M hM;
    let B_r := fun r : Radii M => collarBoundary d q (outerRegion d L q u r.1);
    -(R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
      π_r.mean (fun r =>
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) +
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, fiveEnergy d R q f Q) -
      (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
        s₁ ^ (d.toNat - 1) * π_r.mean (fun r => ((B_r r).card : ℝ) * nsq f) -
      π_r.mean (fun r => (Cw / s₁) *
        ∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) -
      C_red1 * δ * s₁ ^ d.toNat * cubeWeight D J f (active d L q M u) -
      (ξ_glue + ξ_red + ξ_one) * vol d R (Finset.univ : Region d L) ≤
    target := by
  intro s₁ π_r B_r
  have hs₁_eq : s₁ = (q : ℝ) / R := by dsimp only [s₁, width]; rw [← hR_eq]
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁_ge1
  have h1d_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le1
  have h1d_le1 : 1 - δ ≤ 1 := by linarith only [hδ_nn]
  have hper_r : ∀ r : Radii M, 0 < π_r.weight r →
      -(R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
        ((1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (p_rep r σ I).excess W R μ Finset.univ)) +
          c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, fiveEnergy d R q f Q) -
        (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
          s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) -
        ((Cw / s₁) * ∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) -
        C_red1 * δ * s₁ ^ d.toNat * cubeWeight D J f (active d L q M u) -
        (ξ_glue + ξ_red + ξ_one) * vol d R (Finset.univ : Region d L) ≤
      target := by
    intro r _
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    have hcr := hcol r
    let O_r := outerRegion d L q u r.1
    have hcut_mean :
        G r + H r -
          (d.toReal * A / R) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) ≤ target := by
      have h1 := hcr.cut
      have hbnd := mean_boundary_cut_le D.positive D.divides hR hw.le hA hcr.surface_law
        (fun η => ‖f η‖)
      rw [show nsq (fun η => ‖f η‖) = nsq f by simp [nsq]] at hbnd
      rw [← hs₁_eq] at hbnd
      have hsurf_sub : ((surfaceCubes d q O_r).card : ℝ) ≤ ((B_r r).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (surfaceCubes_subset_collarBoundary O_r)
      have hbnd2 : (d.toReal * A / R) *
          (s₁ ^ (d.toNat - 1) * ((surfaceCubes d q O_r).card : ℝ) * nsq f) ≤
          (d.toReal * A / R) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) := by
        have hd_nn := (Sec1.dim_toReal_pos d).le
        have hm := mul_le_mul_of_nonneg_right hsurf_sub (nsq_nonneg f)
        have hm2 := mul_le_mul_of_nonneg_left hm
          (show 0 ≤ (d.toReal * A / R) * s₁ ^ (d.toNat - 1) by positivity)
        have hid1 : (d.toReal * A / R) *
            (s₁ ^ (d.toNat - 1) * ((surfaceCubes d q O_r).card : ℝ) * nsq f) =
          ((d.toReal * A / R) * s₁ ^ (d.toNat - 1)) *
            (((surfaceCubes d q O_r).card : ℝ) * nsq f) := by ring
        have hid2 : ((d.toReal * A / R) * s₁ ^ (d.toNat - 1)) * (((B_r r).card : ℝ) * nsq f) =
            (d.toReal * A / R) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) := by ring
        linarith only [hm2, hid1, hid2]
      linarith only [h1, hbnd, hbnd2]
    have hvol_Or :
        -(R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) ≤
          -(R ^ 2 * R ^ d.toNat * p_site) * vol d R O_r := by
      have hv := outerRegion_vol_le D.positive D.divides hR u r.1
      have hm := mul_le_mul_of_nonneg_left hv
        (show 0 ≤ R ^ 2 * R ^ d.toNat * p_site by positivity)
      have hcancel : (R ^ 2 * R ^ d.toNat * p_site) *
          (((torusSites d L : ℝ) - Grid.nonfull d L q u) / R ^ d.toNat) =
          (R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) := by
        have hRd_ne : R ^ d.toNat ≠ 0 := (pow_pos hR _).ne'
        field_simp [hRd_ne]
      rw [hcancel] at hm
      dsimp only [O_r]
      linarith only [hm]
    obtain ⟨S_φ, S_ψ, hSφ_sub, hSψ_sub, hred⟩ := hcr.prop_reduction
    have hhot_r := hhot r S_ψ hSψ_sub
    have hSφ_pen :
        C_red2 * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_φ ≤
          (4 * C_red2 / s₁) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) := by
      have hcw_φ := cubeWeight_subset_collarBoundary_le D hJ hb1
        hr_lo (by omega : r.1 + 10 ≤ M) hf hSφ_sub
      have hm := mul_le_mul_of_nonneg_left hcw_φ
        (show 0 ≤ C_red2 * s₁ ^ (d.toNat - 2) by positivity)
      refine hm.trans (le_of_eq ?_)
      have hs_pow : s₁ ^ (d.toNat - 1) = s₁ * s₁ ^ (d.toNat - 2) := by
        (cases d <;> simp [Dim.toNat]); ring
      rw [hs_pow]
      dsimp only [B_r]
      field_simp [hs₁_pos.ne']
    let Ur := hotCore d L q M R C₂ u f r.1
    let ψ_r := psiHot q Ur
    let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x
    have hone_scaled :
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) ≤
        (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
        C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) +
        (Cw / 2 / s₁) * (∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) +
        ξ_one * vol d R (Finset.univ : Region d L) := by
      have ho := hcr.prop_one_excess
      dsimp only at ho
      rw [← hs₁_eq] at ho
      have hm := mul_le_mul_of_nonneg_left ho h1d_nn
      have hq_absorb :
          (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
            ε_star * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) ≤
          (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) := by
        have hrw : (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
            ε_star * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) =
            (π_I r).mean (fun I => π_σ.mean (fun σ =>
              (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
              ((1 - δ) * ε_star) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) := by
          rw [← Law.mean_scale]
          refine congrArg (π_I r).mean (funext fun I => ?_)
          rw [← Law.mean_scale]
          exact congrArg π_σ.mean (funext fun σ => by ring)
        rw [hrw]
        refine (π_I r).mean_le fun I _ => π_σ.mean_le fun σ _ => ?_
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hε_star (pair_q_nonneg _ W R Iᶜ))
      have hnsq_nn := nsq_nonneg f
      have hC1_drop :
          (1 - δ) * (C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f)) ≤
            C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) :=
        mul_le_of_le_one_left (by positivity) h1d_le1
      have hCw_nn : 0 ≤ (Cw / 2 / s₁) * ∑ Q ∈ B_r r,
          pairedCharge d W K η C₂ q π_σ p_trunc β f Q := by
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ =>
          pairedCharge_nonneg W hR D.positive K η C₂ π_σ p_trunc hβ f Q)
      have hCw_drop := mul_le_of_le_one_left hCw_nn h1d_le1
      have hξ_drop : (1 - δ) * (ξ_one * vol d R (Finset.univ : Region d L)) ≤
          ξ_one * vol d R (Finset.univ : Region d L) :=
        mul_le_of_le_one_left (by unfold vol; positivity) h1d_le1
      simp only [mul_add] at hm
      linarith only [hm, hq_absorb, hC1_drop, hCw_drop, hξ_drop]
    have hglue := hcr.prop_glue
    dsimp only at hglue hred hhot_r
    rw [← hs₁_eq] at hglue hred
    have hpaired_sum :
        (Cw / 2 / s₁) * (∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) +
        (Cw / 2 / s₁) * (∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q) =
        (Cw / s₁) * ∑ Q ∈ B_r r, pairedCharge d W K η C₂ q π_σ p_trunc β f Q := by ring
    have hsurf_comb :
        C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) +
        C₁ * (1 / w + b) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) +
        (4 * C_red2 / s₁) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) +
        (d.toReal * A / R) * s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) =
        (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
          s₁ ^ (d.toNat - 1) * (((B_r r).card : ℝ) * nsq f) := by ring
    have hvol_comb :
        ξ_glue * vol d R (Finset.univ : Region d L) +
        ξ_red * vol d R (Finset.univ : Region d L) +
        ξ_one * vol d R (Finset.univ : Region d L) =
        (ξ_glue + ξ_red + ξ_one) * vol d R (Finset.univ : Region d L) := by ring
    have hw_eq : width d J q = (q : ℝ) / R := hs₁_eq
    dsimp only [s₁, O_r, B_r, Ur, ψ_r, hψ_r] at *
    simp only [hw_eq] at hcut_mean hvol_Or hglue hred hhot_r
    simp only [hw_eq] at hSφ_pen hone_scaled hpaired_sum hsurf_comb hvol_comb ⊢
    linarith only [hcut_mean, hvol_Or, hglue, hred, hhot_r, hSφ_pen, hone_scaled,
      hpaired_sum, hsurf_comb, hvol_comb]
  have hmean := π_r.mean_le hper_r
  rw [π_r.mean_const] at hmean
  refine le_trans (le_of_eq ?_) hmean
  simp only [sub_eq_add_neg, Law.mean_add, Law.mean_const,
    show ∀ g : Radii M → ℝ, π_r.mean (fun r => -g r) = -π_r.mean g from
      fun g => by simpa using π_r.mean_scale (-1) g]
  rw [← Law.mean_scale]

end Step1RandomCollar
section DeterministicAbsorption

variable {d : Dim} {L h q : ℕ} [NeZero L]

/-- **Deterministic Section 6 rescaled absorption**:
Combines Step 1 (`step1_random_collar`), Step 2 (`step2_gain`), and Step 3
(`mean_collarBoundary_mul_nsq_le` + `mean_collarBoundary_charge_absorb`) on a fixed finite torus
for a normalized leaf state `f` (`nsq f = 1`), yielding the positive payment
`c_* b^((d-1)/d) s₁^(d-1) · D.complexPayment J u f` whenever the three explicit numerical absorption
conditions (`hsurf_abs`, `hcharge_abs` + `htail_abs`, `hdelta_abs`) hold. -/
theorem absorb_deterministic_rescaled {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells d L R w)
    {J b m p_site μ η A C₁ C₂ Cw C_β C_hz C_red1 C_red2
      c_T c_pay c_cell c_hot δ δ_out δ_β ε_star ξ_glue ξ_red ξ_one ξ_T : ℝ}
    {M : ℕ} (hM : 20 ≤ M)
    (hJ : 0 < J) (hR_eq : R = polaronR d (4 / J))
    (hR1 : 1 ≤ R) (hw1 : 1 ≤ w)
    (hRq : 4 * R ≤ (q : ℝ)) (h21 : 21 * w * R ≤ (q : ℝ))
    (hA : 0 ≤ A) (hb_pos : 0 < b) (hb1 : b ≤ 1) (hp_nn : 0 ≤ p_site)
    (hC₁ : 0 ≤ C₁) (hC₂ : 1 ≤ C₂) (hCw : 0 ≤ Cw)
    (hC_β : 0 ≤ C_β) (hC_hz : 0 < C_hz) (hCred1 : 0 ≤ C_red1) (hCred2 : 0 ≤ C_red2)
    (hc_T : 0 < c_T) (hc_pay : 0 < c_pay) (hc_cell : 0 < c_cell) (hc_hot : 0 < c_hot)
    (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_out_nn : 0 ≤ δ_out) (hδ_β_nn : 0 ≤ δ_β)
    (hε_star : (1 - δ) * ε_star ≤ δ / 4)
    (hξ_one : 0 ≤ ξ_one) (hξ_T : 0 ≤ ξ_T)
    {u : Sites d L → Kind} {f : CWave d L}
    (hf : D.complexAllowed J b M u f) (hnsq : nsq f = 1)
    {T : Pair d L → Sites d L → ℝ}
    (hT : CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T)
    {β : Sites d L → ℝ} {π_σ : Law ι_σ} {p_raw p_trunc : ι_σ → Pair d L}
    (hσ : ComplexSpinLaw D K J b η C₂ C_β δ_out δ_β M u f β π_σ p_raw p_trunc)
    {π_I : Radii M → Law (Region d L)}
    {p_rep : Radii M → ι_σ → Region d L → Pair d L}
    {G H : Radii M → ℝ} {target : ℝ}
    (hcol : ∀ r : Radii M,
      RadiusCollarInput D W K J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 δ ε_star
        ξ_glue ξ_red ξ_one M r.1 u f β π_σ p_trunc (π_I r) (p_rep r) (G r) (H r) target)
    (hhot : ∀ r : Radii M,
      (∀ S_ψ : Finset (Sites d L), S_ψ ⊆ hotZone d L q M R C₂ u f r.1 →
        let Ur := hotCore d L q M R C₂ u f r.1
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, fiveEnergy d R q f Q ≤
          weightedKinetic d R (psiTildeHot q Ur) f -
            (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) f -
            C_red2 * width d J q ^ (d.toNat - 2) * cubeWeight D J f S_ψ) ∧
      (cubeWeight D J f (hotZone d L q M R C₂ u f r.1) ≤
        C_hz * (width d J q ^ d.toNat)⁻¹ *
          ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, fiveEnergy d R q f Q))
    (hs₁_hot : 16 * ((c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))) *
      ((3 : ℝ) ^ d.toNat + 2) * C_hz ≤ c_hot * width d J q)
    (hsurf_abs :
      let s₁ := width d J q
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal))
    (hcharge_abs :
      let s₁ := width d J q
      let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
        ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
      147456 * Cw ≤ cw_eff * s₁)
    (htail_abs :
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ d.toNat * (1 / 2 : ℝ) ^ M ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal))
    (hdelta_abs :
      let s₁ := width d J q
      let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1))
      let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
        ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
      let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
      let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
        (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
      let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
        cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
      (C_red1 * δ * s₁ ^ d.toNat * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) +
        C_err) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1)) :
    let s₁ := width d J q;
    let c_star := (c_T * c_pay) / (16 * ((3 : ℝ) ^ d.toNat + 1));
    -(R ^ 2 * p_site) * ((torusSites d L : ℝ) - Grid.nonfull d L q u) +
      c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.complexPayment J u f -
      (ξ_glue + ξ_red + ξ_one + ξ_T) * vol d R (Finset.univ : Region d L) ≤
    target := by
  intro s₁ c_star
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hs₁_eq : s₁ = (q : ℝ) / R := by dsimp only [s₁, width]; rw [← hR_eq]
  have hs₁_ge4 : 4 ≤ s₁ := by rw [hs₁_eq, le_div_iff₀ hR_pos]; exact hRq
  have hs₁_ge1 : 1 ≤ s₁ := by linarith only [hs₁_ge4]
  have hpay_nn : 0 ≤ D.complexPayment J u f := D.complexPayment_nonneg hJ u f
  let π_r := radiusLaw M hM
  let cw_eff := min ((c_T * c_cell) / (4 * (C_β + 1)))
    ((c_hot * C₂) / (8 * (11 : ℝ) ^ d.toNat))
  have hcw_pos : 0 < cw_eff := lt_min (by positivity) (by positivity)
  let t_thresh := min (b / 72) (1 / (64 * rhoStarConst d * s₁ ^ d.toNat))
  let C_t := 4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) *
    (1 + 3 / t_thresh) * ((3 : ℝ) ^ d.toNat + 2)
  let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * δ_out +
    cw_eff * ((2 : ℝ) * M + 1) ^ d.toNat * δ_β
  let g_ch := pairedCharge d W K η C₂ q π_σ p_trunc β f
  -- 1. Step 1 (Equation (6.3)):
  have hstep1 := step1_random_collar D W K hM hJ hR_eq hR_pos hw_pos hA hb_pos hb1 hp_nn
    hC₁ hCw hCred2 hδ_nn (hδ_half.trans (by norm_num)) hε_star hξ_one hs₁_ge1 hf
    hσ.beta_nonneg hcol (fun r => (hhot r).1)
  -- 2. Step 2 (Equation (6.4)) averaged over `r ~ radiusLaw M hM`:
  have hstep2_mean :
      4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.complexPayment J u f +
        π_r.mean (fun r => cw_eff *
          ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r.1 - 9)), g_ch Q) -
        C_err * D.complexPayment J u f -
        ξ_T * vol d R (Finset.univ : Region d L) ≤
      π_r.mean (fun r =>
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) +
        c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, fiveEnergy d R q f Q) := by
    have hper : ∀ r : Radii M, 0 < π_r.weight r →
        4 * c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.complexPayment J u f +
          cw_eff * ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r.1 - 9)), g_ch Q -
          C_err * D.complexPayment J u f -
          ξ_T * vol d R (Finset.univ : Region d L) ≤
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) +
          c_hot * ∑ Q ∈ hotCubesAt d L q M R C₂ u f r.1, fiveEnergy d R q f Q := by
      intro r _
      obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
      exact step2_gain D W K hJ hR_eq hR1 hw1 hRq h21 hb_pos hb1 hC₂ hC_β hC_hz
        hc_T hc_pay hc_cell hc_hot hδ_nn hδ_half hδ_out_nn hδ_β_nn hξ_T
        hr_lo (by omega : r.1 + 10 ≤ M) hf hnsq (hhot r).2 hT hσ
        (hcol r).interior_loc (hcol r).prop_one_preserves hs₁_hot
    have hm := π_r.mean_le hper
    refine le_trans (le_of_eq ?_) hm
    simp only [sub_eq_add_neg, Law.mean_add, Law.mean_const]
  -- 3. Step 3a: Surface boundary expectation bound (first copy of `c_star b^((d-1)/d) s₁^(d-1) Pay`):
  have hstep3_surf :
      (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) * s₁ ^ (d.toNat - 1) *
          π_r.mean (fun r => ((collarBoundary d q (outerRegion d L q u r.1)).card : ℝ) * nsq f) ≤
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.complexPayment J u f := by
    have hmb := mean_collarBoundary_mul_nsq_le D hJ u f hM
    have hcoeff_nn : 0 ≤ (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
        s₁ ^ (d.toNat - 1) := by
      have := Sec1.dim_toReal_pos d; positivity
    have h1 := mul_le_mul_of_nonneg_left hmb hcoeff_nn
    have h2 : (61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R)) *
        (s₁ ^ (d.toNat - 1) * D.complexPayment J u f) ≤
        (c_star * b ^ ((d.toReal - 1) / d.toReal)) *
        (s₁ ^ (d.toNat - 1) * D.complexPayment J u f) :=
      mul_le_mul_of_nonneg_right hsurf_abs (by positivity)
    have hid1 : (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R) *
        s₁ ^ (d.toNat - 1) * (61450 * D.complexPayment J u f) =
        (61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + d.toReal * A / R)) *
        (s₁ ^ (d.toNat - 1) * D.complexPayment J u f) := by ring
    have hid2 : (c_star * b ^ ((d.toReal - 1) / d.toReal)) *
        (s₁ ^ (d.toNat - 1) * D.complexPayment J u f) =
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.complexPayment J u f := by ring
    linarith only [h1, h2, hid1, hid2]
  -- 4. Step 3b: Dyadic collar charge absorption + outer tail (second copy):
  have hstep3_charge :
      π_r.mean (fun r => (Cw / s₁) *
          ∑ Q ∈ collarBoundary d q (outerRegion d L q u r.1), g_ch Q) ≤
        π_r.mean (fun r => cw_eff *
          ∑ Q ∈ (collar d L q M u).filter (withinDist d L q u (r.1 - 9)), g_ch Q) +
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.complexPayment J u f := by
    have hg_nn : ∀ a, 0 ≤ g_ch a :=
      pairedCharge_nonneg W hR_pos D.positive K η C₂ π_σ p_trunc hσ.beta_nonneg f
    have hg_cap : ∀ a ∈ collar d L q M u, g_ch a ≤ 2 * width d J q ^ d.toNat * nsq f := by
      intro a _
      have hc := pairedCharge_le_two_vol (q := q) W K η C₂ π_σ p_trunc β f a
      rwa [← hs₁_eq] at hc
    have hch := mean_collarBoundary_charge_absorb D hJ hCw hcw_pos.le u f hM
      g_ch hg_nn hg_cap hcharge_abs
    have htail := mul_le_mul_of_nonneg_right htail_abs
      (show 0 ≤ s₁ ^ (d.toNat - 1) * D.complexPayment J u f by positivity)
    have hid : (c_star * b ^ ((d.toReal - 1) / d.toReal)) *
        (s₁ ^ (d.toNat - 1) * D.complexPayment J u f) =
        c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.complexPayment J u f := by ring
    dsimp only [π_r, s₁] at hch ⊢
    linarith only [hch, htail, hid]
  -- 5. Step 3c: Small-`δ` active/truncation absorption (third copy):
  have hstep3_delta :
      C_red1 * δ * s₁ ^ d.toNat * cubeWeight D J f (active d L q M u) +
        C_err * D.complexPayment J u f ≤
      c_star * b ^ ((d.toReal - 1) / d.toReal) * s₁ ^ (d.toNat - 1) * D.complexPayment J u f := by
    have hact := active_cubeWeight_le D hJ hb1 hf
    have h1 := mul_le_mul_of_nonneg_left hact
      (show 0 ≤ C_red1 * δ * s₁ ^ d.toNat by positivity)
    have h2 := mul_le_mul_of_nonneg_right hdelta_abs hpay_nn
    have hid : C_red1 * δ * s₁ ^ d.toNat *
        ((4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) * D.complexPayment J u f) +
        C_err * D.complexPayment J u f =
        (C_red1 * δ * s₁ ^ d.toNat * (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * s₁ ^ d.toNat) +
          C_err) * D.complexPayment J u f := by ring
    dsimp only [s₁] at h1 ⊢
    linarith only [h1, h2, hid]
  have hvol_add :
      (ξ_glue + ξ_red + ξ_one) * vol d R (Finset.univ : Region d L) +
        ξ_T * vol d R (Finset.univ : Region d L) =
      (ξ_glue + ξ_red + ξ_one + ξ_T) * vol d R (Finset.univ : Region d L) := by ring
  dsimp only [π_r, s₁, g_ch] at hstep1 hstep2_mean hstep3_surf hstep3_charge hstep3_delta ⊢
  linarith only [hstep1, hstep2_mean, hstep3_surf, hstep3_charge, hstep3_delta, hvol_add]

end DeterministicAbsorption

end Absorb.ZCase
end WeakExchange
