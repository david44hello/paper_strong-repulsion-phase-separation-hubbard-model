-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Planar estimates for complex states adapted from SquareTJ.Leaf2D.
module

public import FixedU.PlanarExcess
public import FixedU.Section45Z
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb.ZCase

open Filter Topology SquareTJ SquareTJ.PlanarZ FixedU
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators ComplexOrder

section PlanarDefinitions

variable {L q : ℕ} [NeZero L]

/-- Planar paired charge
`g₂(Q) = min(β(Q) + (K_{5Q} - C₂ s₁²)_+ + D_pos Q, s₁²) + E_* min(γ_Q(Γ, P), s₁²)`,
where `γ_Q(Γ, P) = badCharge_{3Q} + (q_{3Q}(Γ) - 9 C₂ s₁²)_+` uses the exact [K]
threshold `3^2 C₂ = 9 C₂` (`K:754`, `Pair.gammaCube`) while the physical charge uses `C₂` (`K:853`). -/
def pairedCharge2D {ι_σ : Type} [Fintype ι_σ]
    (W : Window) {R w : ℝ} (K : ι_σ → Cells .d2 L R w)
    (η C₂ : ℝ) (q : ℕ) (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair .d2 L)
    (β D_pos : Sites .d2 L → ℝ) (f : CWave .d2 L) (Q : Sites .d2 L) : ℝ :=
  let s₁ := (q : ℝ) / R
  min (stateGamma .d2 R C₂ q β f Q + D_pos Q) (s₁ ^ Dim.d2.toNat * nsq f) +
    (π_σ.mean fun σ => min ((K σ).charge W η (9 * C₂) q (p_trunc σ) Q) (s₁ ^ Dim.d2.toNat)) * nsq f

lemma pairedCharge2D_nonneg {ι_σ : Type} [Fintype ι_σ]
    (W : Window) {R w : ℝ} (_hR : 0 < R) (_hq : 0 < q) (K : ι_σ → Cells .d2 L R w)
    (η C₂ : ℝ) (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair .d2 L)
    {β D_pos : Sites .d2 L → ℝ} (hβ : ∀ a, 0 ≤ β a) (hD : ∀ a, 0 ≤ D_pos a)
    (f : CWave .d2 L) (Q : Sites .d2 L) :
    0 ≤ pairedCharge2D W K η C₂ q π_σ p_trunc β D_pos f Q := by
  unfold pairedCharge2D stateGamma
  have hsv : 0 ≤ ((q : ℝ) / R) ^ Dim.d2.toNat * nsq f :=
    mul_nonneg (by positivity) (nsq_nonneg f)
  have hs2 : 0 ≤ ((q : ℝ) / R) ^ Dim.d2.toNat := by positivity
  refine add_nonneg (le_min ?_ hsv) (mul_nonneg ?_ (nsq_nonneg f))
  · exact add_nonneg (add_nonneg (hβ Q) (le_max_left 0 _)) (hD Q)
  · refine Finset.sum_nonneg fun σ _ => mul_nonneg (π_σ.nonnegative σ) (le_min ?_ hs2)
    unfold Cells.charge
    refine add_nonneg ?_ (le_max_left 0 _)
    unfold Cells.badCharge
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · have htr : 0 ≤ (p_trunc σ).localTrace ((K σ).large a) :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
          (Complex.nonneg_iff.mp ((p_trunc σ).positive.diag_nonneg (i := (x, i)))).1
      linarith
    · exact le_rfl

lemma pairedCharge2D_le_two_vol {ι_σ : Type} [Fintype ι_σ]
    (W : Window) {R w : ℝ} (K : ι_σ → Cells .d2 L R w)
    (η C₂ : ℝ) (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair .d2 L)
    (β D_pos : Sites .d2 L → ℝ) (f : CWave .d2 L) (Q : Sites .d2 L) :
    pairedCharge2D W K η C₂ q π_σ p_trunc β D_pos f Q ≤
      2 * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq f := by
  unfold pairedCharge2D
  set s₁ := (q : ℝ) / R
  have h1 : min (stateGamma .d2 R C₂ q β f Q + D_pos Q) (s₁ ^ Dim.d2.toNat * nsq f) ≤
      s₁ ^ Dim.d2.toNat * nsq f := min_le_right _ _
  have h2 : π_σ.mean (fun σ => min ((K σ).charge W η (9 * C₂) q (p_trunc σ) Q) (s₁ ^ Dim.d2.toNat)) ≤
      s₁ ^ Dim.d2.toNat := by
    calc π_σ.mean (fun σ => min ((K σ).charge W η (9 * C₂) q (p_trunc σ) Q) (s₁ ^ Dim.d2.toNat))
        ≤ π_σ.mean (fun _ => s₁ ^ Dim.d2.toNat) := π_σ.mean_le fun _ _ => min_le_right _ _
      _ = s₁ ^ Dim.d2.toNat := π_σ.mean_const _
  have h2' := mul_le_mul_of_nonneg_right h2 (nsq_nonneg f)
  linarith

/-- Key pointwise decomposition: `pairedCharge2D Q ≤ pairedCharge Q + D_pos Q` for `0 ≤ C₂`
(since `9 C₂ ≥ C₂`, the one-body term with threshold `9 C₂` is at most the one with threshold `C₂`). -/
lemma pairedCharge2D_le_add {ι_σ : Type} [Fintype ι_σ]
    (W : Window) {R w : ℝ} (K : ι_σ → Cells .d2 L R w)
    (η C₂ : ℝ) (hC₂ : 0 ≤ C₂) (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair .d2 L)
    (β D_pos : Sites .d2 L → ℝ) (hD : ∀ a, 0 ≤ D_pos a)
    (f : CWave .d2 L) (Q : Sites .d2 L) :
    pairedCharge2D W K η C₂ q π_σ p_trunc β D_pos f Q ≤
      pairedCharge .d2 W K η C₂ q π_σ p_trunc β f Q + D_pos Q := by
  unfold pairedCharge2D pairedCharge
  have hmin : ∀ a b M : ℝ, 0 ≤ b → min (a + b) M ≤ min a M + b := fun a b M hb => by
    rcases le_total a M with h | h
    · rw [min_eq_left h]
      exact min_le_left (a + b) M
    · rw [min_eq_right h]
      exact (min_le_right (a + b) M).trans (le_add_of_nonneg_right hb)
  have hmean_le :
      π_σ.mean (fun σ => min ((K σ).charge W η (9 * C₂) q (p_trunc σ) Q) (((q : ℝ) / R) ^ Dim.d2.toNat)) ≤
      π_σ.mean (fun σ => min ((K σ).charge W η C₂ q (p_trunc σ) Q) (((q : ℝ) / R) ^ Dim.d2.toNat)) := by
    refine π_σ.mean_le fun σ _ => min_le_min_right _ ?_
    unfold Cells.charge
    have hpow : 0 ≤ ((q : ℝ) / R) ^ Dim.d2.toNat := by norm_num [Dim.toNat]; positivity
    exact add_le_add le_rfl (max_le_max le_rfl (by nlinarith))
  have hm := mul_le_mul_of_nonneg_right hmean_le (nsq_nonneg f)
  linarith [hmin (stateGamma .d2 R C₂ q β f Q) (D_pos Q)
      (((q : ℝ) / R) ^ Dim.d2.toNat * nsq f) (hD Q), hm]

/-- Per-radius planar collar input encoding Propositions 7.2, 7.3, and 7.4 of [K]
on `O_r = outerRegion .d2 L q u r` for a unit-norm leaf state `f`. -/
structure RadiusCollarInput2D {ι_σ : Type} [Fintype ι_σ]
    (D : Grid .d2 L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells .d2 L R w)
    (J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 C_red3 c_D δ ε_star ξ_glue ξ_red ξ_one : ℝ)
    (M r : ℕ)
    (u : Sites .d2 L → Kind) (f : CWave .d2 L) (β D_pos : Sites .d2 L → ℝ)
    (π_σ : Law ι_σ) (p_trunc : ι_σ → Pair .d2 L)
    (π_I : Law (Region .d2 L)) (p_rep : ι_σ → Region .d2 L → Pair .d2 L)
    (inside outside target : ℝ) : Prop where
  cut : inside + outside - π_I.mean (fun I => (boundary .d2 L I).card * nsq f / R ^ Dim.d2.toNat) ≤ target
  surface_law : SurfaceLaw .d2 R w A q (outerRegion .d2 L q u r) π_I
  interior_loc : ∀ I, 0 < π_I.weight I →
    I ⊆ thicken .d2 (2 * (q : ℝ)) (outerRegion .d2 L q u r)
  /-- **Proposition 7.3 (`prop:glue2`)**: gluing lower bound on `E[G_I(f)]` with `g₂(Q)`. -/
  prop_glue2 :
    (let O_r := outerRegion .d2 L q u r;
     let B_r := collarBoundary .d2 q O_r;
     let s₁ := (q : ℝ) / R;
     -(R ^ 2 * R ^ Dim.d2.toNat * p_site) * vol .d2 R O_r -
       C₁ * (1 / w + b) * s₁ * ((B_r.card : ℝ) * nsq f) -
       (Cw / 2 / s₁) * (∑ Q ∈ B_r, pairedCharge2D W K η C₂ q π_σ p_trunc β D_pos f Q) -
       ξ_glue * vol .d2 R (Finset.univ : Region .d2 L) ≤
     inside)
  /-- **Proposition 7.2 (`prop:reduction2`)**: 2D reduction with `c_D ∑_{Q ∈ A_r} (D_Q)_+` gain
  and `C_red3 * M² * Pay` boundary cost from `S₃`. -/
  prop_reduction2 :
    (∃ (S_φ S_ψ : Finset (Sites .d2 L)),
      S_φ ⊆ collarBoundary .d2 q (outerRegion .d2 L q u r) ∧
      S_ψ ⊆ hotZone .d2 L q M R C₂ u f r ∧
      let Ur := hotCore .d2 L q M R C₂ u f r;
      let ψ_r := psiHot q Ur;
      let ψt_r := psiTildeHot q Ur;
      let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x;
      let s₁ := (q : ℝ) / R;
      π_I.mean (fun I => π_σ.mean (fun σ =>
          (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
        weightedKinetic .d2 R ψt_r f -
        (R ^ 2 * m) * weightedOccupation ψt_r f +
        c_D * ∑ Q ∈ eligibleCubes L q M R C₂ u f r, D_pos Q -
        C_red1 * δ * s₁ ^ 2 * cubeWeight D J f (active .d2 L q M u) -
        C_red2 * cubeWeight D J f S_φ -
        C_red2 * cubeWeight D J f S_ψ -
        C_red3 * (M : ℝ) ^ 2 * D.complexPayment J u f -
        ξ_red * vol .d2 R (Finset.univ : Region .d2 L) ≤
      outside)
  /-- **Proposition 7.4 (`prop:one2`)**: preservation and excess bound for the one-body collar. -/
  prop_one2_preserves :
    ∀ σ, 0 < π_σ.weight σ → ∀ I, 0 < π_I.weight I →
      Pair.preserves R
        (scalePair (p_trunc σ) (psiHot q (hotCore .d2 L q M R C₂ u f r))
          (fun x => psiHot_mem_Icc q _ x))
        (p_rep σ I) Iᶜ
  prop_one2_excess :
    (let O_r := outerRegion .d2 L q u r;
     let B_r := collarBoundary .d2 q O_r;
     let Ur := hotCore .d2 L q M R C₂ u f r;
     let ψ_r := psiHot q Ur;
     let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x;
     let s₁ := (q : ℝ) / R;
     π_I.mean (fun I => π_σ.mean (fun σ => (p_rep σ I).excess W R μ Finset.univ)) ≤
       π_I.mean (fun I => π_σ.mean (fun σ =>
         (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
         ε_star * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
       C₁ * (1 / w + b) * s₁ * ((B_r.card : ℝ) * nsq f) +
       (Cw / 2 / s₁) * (∑ Q ∈ B_r, pairedCharge2D W K η C₂ q π_σ p_trunc β D_pos f Q) +
       ξ_one * vol .d2 R (Finset.univ : Region .d2 L))

end PlanarDefinitions

section PlanarStep123

variable {L h q : ℕ} [NeZero L]

private lemma pair_q_nonneg_2d (p : Pair .d2 L) (W : Window) (R : ℝ) (Y : Region .d2 L) :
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

set_option maxHeartbeats 1600000 in
/-- **Deterministic Section 8 rescaled absorption (`absorb2D_deterministic_rescaled`)**:
combines Propositions 7.2, 7.3, 7.4 with `WeakExchange.Absorb.step2_gain` and the planar
`c_D ∑_{A_r} D_pos` gain to prove the exact Section 8 leaf lower bound on a finite 2D torus. -/
theorem absorb2D_deterministic_rescaled {ι_σ : Type} [Fintype ι_σ]
    (D : Grid .d2 L q) (W : Window)
    {R w : ℝ} (K : ι_σ → Cells .d2 L R w)
    {J b m p_site μ η A C₁ C₂ Cw C_β C_hz C_red1 C_red2 C_red3
      c_T c_pay c_cell c_hot c_D δ δ_out δ_β ε_star ξ_glue ξ_red ξ_one ξ_T : ℝ}
    {M : ℕ} (hM : 20 ≤ M)
    (hJ : 0 < J) (hR_eq : R = polaronR .d2 (4 / J))
    (hR1 : 1 ≤ R) (hw1 : 1 ≤ w)
    (hRq : 4 * R ≤ (q : ℝ)) (h21 : 21 * w * R ≤ (q : ℝ))
    (hA : 0 ≤ A) (hb_pos : 0 < b) (hb1 : b ≤ 1) (hp_nn : 0 ≤ p_site)
    (hC₁ : 0 ≤ C₁) (hC₂ : 1 ≤ C₂) (hCw : 0 ≤ Cw)
    (hC_β : 0 ≤ C_β) (hC_hz : 0 < C_hz)
    (hCred1 : 0 ≤ C_red1) (hCred2 : 0 ≤ C_red2) (hCred3 : 0 ≤ C_red3)
    (hc_T : 0 < c_T) (hc_pay : 0 < c_pay) (hc_cell : 0 < c_cell)
    (hc_hot : 0 < c_hot) (hc_D : 0 < c_D)
    (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_out_nn : 0 ≤ δ_out) (hδ_β_nn : 0 ≤ δ_β)
    (hε_star : (1 - δ) * ε_star ≤ δ / 4)
    (hξ_one : 0 ≤ ξ_one) (hξ_T : 0 ≤ ξ_T)
    {u : Sites .d2 L → Kind} {f : CWave .d2 L}
    (hf : D.complexAllowed J b M u f) (hnsq : nsq f = 1)
    {T : Pair .d2 L → Sites .d2 L → ℝ}
    (hT : CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T)
    {β D_pos : Sites .d2 L → ℝ} {π_σ : Law ι_σ} {p_raw p_trunc : ι_σ → Pair .d2 L}
    (hD_nn : ∀ a, 0 ≤ D_pos a)
    (hσ : ComplexSpinLaw D K J b η C₂ C_β δ_out δ_β M u f β π_σ p_raw p_trunc)
    {π_I : Radii M → Law (Region .d2 L)}
    {p_rep : Radii M → ι_σ → Region .d2 L → Pair .d2 L}
    {G H : Radii M → ℝ} {target : ℝ}
    (hcol : ∀ r : Radii M,
      RadiusCollarInput2D D W K J b m p_site μ η A C₁ C₂ Cw C_red1 C_red2 C_red3 c_D
        δ ε_star ξ_glue ξ_red ξ_one M r.1 u f β D_pos π_σ p_trunc (π_I r) (p_rep r) (G r) (H r) target)
    (hhot : ∀ r : Radii M,
      (∀ S_ψ : Finset (Sites .d2 L), S_ψ ⊆ hotZone .d2 L q M R C₂ u f r.1 →
        let Ur := hotCore .d2 L q M R C₂ u f r.1;
        c_hot * ∑ Q ∈ hotCubesAt .d2 L q M R C₂ u f r.1, fiveEnergy .d2 R q f Q ≤
          weightedKinetic .d2 R (psiTildeHot q Ur) f -
            (R ^ 2 * m) * weightedOccupation (psiTildeHot q Ur) f -
            C_red2 * cubeWeight D J f S_ψ) ∧
      (cubeWeight D J f (hotZone .d2 L q M R C₂ u f r.1) ≤
        C_hz * (width .d2 J q ^ 2)⁻¹ *
          ∑ Q ∈ hotCubesAt .d2 L q M R C₂ u f r.1, fiveEnergy .d2 R q f Q))
    (hs₁_hot : 16 * ((c_T * c_pay) / 160) * 11 * C_hz ≤ (c_hot / 2) * width .d2 J q)
    (hsurf_abs :
      let s₁ := width .d2 J q;
      let c_star := (c_T * c_pay) / 160;
      61450 * (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + 2 * A / R) +
        C_red3 * (M : ℝ) ^ 2 / s₁ ≤
        c_star * b ^ ((1 : ℝ) / 2))
    (hcharge_abs :
      let s₁ := width .d2 J q;
      let cw_eff := min (min ((c_T * c_cell) / (4 * (C_β + 1)))
        (((c_hot / 2) * C₂) / 968)) c_D;
      147456 * Cw ≤ cw_eff * s₁)
    (htail_abs :
      let c_star := (c_T * c_pay) / 160;
      147456 * (2 : ℝ) ^ 19 * Cw * ((2 : ℝ) * M + 1) ^ 2 * (1 / 2 : ℝ) ^ M ≤
        c_star * b ^ ((1 : ℝ) / 2))
    (hdelta_abs :
      let s₁ := width .d2 J q;
      let c_star := (c_T * c_pay) / 160;
      let cw_base := min ((c_T * c_cell) / (4 * (C_β + 1))) (((c_hot / 2) * C₂) / 968);
      let t_thresh := min (b / 72) (1 / (64 * rhoStarConst .d2 * s₁ ^ 2));
      let C_t := 4 * c_star * b ^ ((1 : ℝ) / 2) * s₁ * (1 + 3 / t_thresh) * 11;
      let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) * δ_out +
        cw_base * ((2 : ℝ) * M + 1) ^ 2 * δ_β;
      (C_red1 * δ * s₁ ^ 2 * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) + C_err) ≤
        c_star * b ^ ((1 : ℝ) / 2) * s₁) :
    let s₁ := width .d2 J q;
    let c_star := (c_T * c_pay) / 160;
    -(R ^ 2 * p_site) * ((torusSites .d2 L : ℝ) - Grid.nonfull .d2 L q u) +
      c_star * b ^ ((1 : ℝ) / 2) * s₁ * D.complexPayment J u f -
      (ξ_glue + ξ_red + ξ_one + ξ_T) * vol .d2 R (Finset.univ : Region .d2 L) ≤
      target := by
  intro s₁ c_star
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  have hs₁_eq : s₁ = (q : ℝ) / R := by dsimp only [s₁, width]; rw [← hR_eq]
  have hs₁_ge4 : 4 ≤ s₁ := by rw [hs₁_eq, le_div_iff₀ hR_pos]; exact hRq
  have hs₁_ge1 : 1 ≤ s₁ := by linarith only [hs₁_ge4]
  have hs₁_pos : 0 < s₁ := by linarith only [hs₁_ge1]
  have hpay_nn : 0 ≤ D.complexPayment J u f := D.complexPayment_nonneg hJ u f
  have h1d_nn : 0 ≤ 1 - δ := by linarith only [hδ_half]
  have h1d_le1 : 1 - δ ≤ 1 := by linarith only [hδ_nn]
  have hd_exp : (Dim.d2.toReal - 1) / Dim.d2.toReal = (1 : ℝ) / 2 := by
    norm_num [Dim.toReal]
  have hd_nat : Dim.d2.toNat = 2 := rfl
  have hd_real : Dim.d2.toReal = 2 := rfl
  let π_r := radiusLaw M hM
  let cw_base := min ((c_T * c_cell) / (4 * (C_β + 1))) (((c_hot / 2) * C₂) / 968)
  let cw_eff := min cw_base c_D
  have hcw_base_pos : 0 < cw_base := lt_min (by positivity) (by positivity)
  have hcw_eff_pos : 0 < cw_eff := lt_min hcw_base_pos hc_D
  let g2 := pairedCharge2D W K η C₂ q π_σ p_trunc β D_pos f
  let g1 := pairedCharge .d2 W K η C₂ q π_σ p_trunc β f
  let B_r := fun r : Radii M => collarBoundary .d2 q (outerRegion .d2 L q u r.1)
  -- Step 1: Per-radius lower bound (Equation (8.2)), averaged over `r ~ π_r`
  have hstep1_per : ∀ r : Radii M, 0 < π_r.weight r →
      -(R ^ 2 * p_site) * ((torusSites .d2 L : ℝ) - Grid.nonfull .d2 L q u) +
        ((1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
            (p_rep r σ I).excess W R μ Finset.univ)) +
          c_hot * ∑ Q ∈ hotCubesAt .d2 L q M R C₂ u f r.1, fiveEnergy .d2 R q f Q +
          c_D * ∑ Q ∈ eligibleCubes L q M R C₂ u f r.1, D_pos Q) -
        (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + 2 * A / R) *
          s₁ * (((B_r r).card : ℝ) * nsq f) -
        C_red3 * (M : ℝ) ^ 2 * D.complexPayment J u f -
        ((Cw / s₁) * ∑ Q ∈ B_r r, g2 Q) -
        C_red1 * δ * s₁ ^ 2 * cubeWeight D J f (active .d2 L q M u) -
        (ξ_glue + ξ_red + ξ_one) * vol .d2 R (Finset.univ : Region .d2 L) ≤
      target := by
    intro r _
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    have hcr := hcol r
    let O_r := outerRegion .d2 L q u r.1
    have hcut_mean :
        G r + H r -
          (2 * A / R) * s₁ * (((B_r r).card : ℝ) * nsq f) ≤
        target := by
      have h1 := hcr.cut
      have hbnd := mean_boundary_cut_le D.positive D.divides hR_pos hw_pos.le hA hcr.surface_law (Flex.normWave f)
      rw [Flex.normWave_nsq] at hbnd
      have hbnd' : (π_I r).mean (fun I => (boundary .d2 L I).card * nsq f / R ^ Dim.d2.toNat) ≤
          (2 * A / R) * (s₁ * ((surfaceCubes .d2 q O_r).card : ℝ) * nsq f) := by
        simpa [← hs₁_eq, Dim.toNat, Dim.toReal] using hbnd
      have hsurf_sub : ((surfaceCubes .d2 q O_r).card : ℝ) ≤ ((B_r r).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (surfaceCubes_subset_collarBoundary O_r)
      have hbnd2 : (2 * A / R) * (s₁ * ((surfaceCubes .d2 q O_r).card : ℝ) * nsq f) ≤
          (2 * A / R) * s₁ * (((B_r r).card : ℝ) * nsq f) := by
        have hm := mul_le_mul_of_nonneg_right hsurf_sub (nsq_nonneg f)
        have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2 * A / R) * s₁ by positivity)
        linarith only [hm2,
          show (2 * A / R) * (s₁ * ((surfaceCubes .d2 q O_r).card : ℝ) * nsq f) =
            ((2 * A / R) * s₁) * (((surfaceCubes .d2 q O_r).card : ℝ) * nsq f) by ring,
          show ((2 * A / R) * s₁) * (((B_r r).card : ℝ) * nsq f) =
            (2 * A / R) * s₁ * (((B_r r).card : ℝ) * nsq f) by ring]
      linarith only [h1, hbnd', hbnd2]
    have hvol_Or :
        -(R ^ 2 * p_site) * ((torusSites .d2 L : ℝ) - Grid.nonfull .d2 L q u) ≤
          -(R ^ 2 * R ^ Dim.d2.toNat * p_site) * vol .d2 R O_r := by
      have hv := outerRegion_vol_le D.positive D.divides hR_pos u r.1
      have hm := mul_le_mul_of_nonneg_left hv
        (show 0 ≤ R ^ 2 * R ^ Dim.d2.toNat * p_site by positivity)
      have hcancel : (R ^ 2 * R ^ Dim.d2.toNat * p_site) *
          (((torusSites .d2 L : ℝ) - Grid.nonfull .d2 L q u) / R ^ Dim.d2.toNat) =
          (R ^ 2 * p_site) * ((torusSites .d2 L : ℝ) - Grid.nonfull .d2 L q u) := by
        have hRd_ne : R ^ Dim.d2.toNat ≠ 0 := (pow_pos hR_pos _).ne'
        field_simp [hRd_ne]
      rw [hcancel] at hm
      dsimp only [O_r]
      linarith only [hm]
    obtain ⟨S_φ, S_ψ, hSφ_sub, hSψ_sub, hred⟩ := hcr.prop_reduction2
    have hhot_r := (hhot r).1 S_ψ hSψ_sub
    have hSφ_pen : C_red2 * cubeWeight D J f S_φ ≤
        (4 * C_red2 / s₁) * s₁ * (((B_r r).card : ℝ) * nsq f) := by
      have hcw_φ := cubeWeight_subset_collarBoundary_le D hJ hb1
        hr_lo (by omega : r.1 + 10 ≤ M) hf hSφ_sub
      have hm := mul_le_mul_of_nonneg_left hcw_φ hCred2
      refine hm.trans (le_of_eq ?_)
      dsimp only [B_r]
      field_simp [hs₁_pos.ne']
    let Ur := hotCore .d2 L q M R C₂ u f r.1
    let ψ_r := psiHot q Ur
    let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => psiHot_mem_Icc q Ur x
    have hone_scaled :
        (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) ≤
        (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (1 - δ) * (scalePair (p_trunc σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (scalePair (p_trunc σ) ψ_r hψ_r).q W R Iᶜ)) +
        C₁ * (1 / w + b) * s₁ * (((B_r r).card : ℝ) * nsq f) +
        (Cw / 2 / s₁) * (∑ Q ∈ B_r r, g2 Q) +
        ξ_one * vol .d2 R (Finset.univ : Region .d2 L) := by
      have ho := hcr.prop_one2_excess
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
          (mul_le_mul_of_nonneg_right hε_star (pair_q_nonneg_2d _ W R Iᶜ))
      have hnsq_nn := nsq_nonneg f
      have hC1_drop :
          (1 - δ) * (C₁ * (1 / w + b) * s₁ * (((B_r r).card : ℝ) * nsq f)) ≤
            C₁ * (1 / w + b) * s₁ * (((B_r r).card : ℝ) * nsq f) :=
        mul_le_of_le_one_left (by positivity) h1d_le1
      have hCw_nn : 0 ≤ (Cw / 2 / s₁) * ∑ Q ∈ B_r r, g2 Q :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ =>
          pairedCharge2D_nonneg W hR_pos D.positive K η C₂ π_σ p_trunc hσ.beta_nonneg hD_nn f Q)
      have hCw_drop := mul_le_of_le_one_left hCw_nn h1d_le1
      have hξ_drop : (1 - δ) * (ξ_one * vol .d2 R (Finset.univ : Region .d2 L)) ≤
          ξ_one * vol .d2 R (Finset.univ : Region .d2 L) :=
        mul_le_of_le_one_left (by unfold vol; positivity) h1d_le1
      simp only [mul_add] at hm
      linarith only [hm, hq_absorb, hC1_drop, hCw_drop, hξ_drop]
    have hglue := hcr.prop_glue2
    dsimp only at hglue hred hhot_r
    rw [← hs₁_eq] at hglue hred
    have hcomb1 : (Cw / 2 / s₁) * (∑ Q ∈ B_r r, g2 Q) + (Cw / 2 / s₁) * (∑ Q ∈ B_r r, g2 Q) =
        (Cw / s₁) * ∑ Q ∈ B_r r, g2 Q := by ring
    have hcomb2 : C₁ * (1 / w + b) * s₁ * (((B_r r).card : ℝ) * nsq f) +
        C₁ * (1 / w + b) * s₁ * (((B_r r).card : ℝ) * nsq f) +
        (4 * C_red2 / s₁) * s₁ * (((B_r r).card : ℝ) * nsq f) +
        (2 * A / R) * s₁ * (((B_r r).card : ℝ) * nsq f) =
        (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + 2 * A / R) * s₁ *
          (((B_r r).card : ℝ) * nsq f) := by ring
    have hcomb3 : ξ_glue * vol .d2 R (Finset.univ : Region .d2 L) +
        ξ_red * vol .d2 R (Finset.univ : Region .d2 L) +
        ξ_one * vol .d2 R (Finset.univ : Region .d2 L) =
        (ξ_glue + ξ_red + ξ_one) * vol .d2 R (Finset.univ : Region .d2 L) := by ring
    dsimp only [s₁, O_r, B_r, Ur, ψ_r, hψ_r, g2] at *
    linarith only [hcut_mean, hvol_Or, hglue, hred, hhot_r, hSφ_pen, hone_scaled,
      hcomb1, hcomb2, hcomb3]
  have hstep1 := π_r.mean_le hstep1_per
  rw [π_r.mean_const] at hstep1
  simp only [sub_eq_add_neg, Law.mean_add, Law.mean_const,
    show ∀ g : Radii M → ℝ, π_r.mean (fun r => -g r) = -π_r.mean g from
      fun g => by simpa using π_r.mean_scale (-1) g] at hstep1
  have hsurf_pull : π_r.mean (fun r =>
      (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + 2 * A / R) * s₁ * (((B_r r).card : ℝ) * nsq f)) =
      (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + 2 * A / R) * s₁ *
        π_r.mean (fun r => ((B_r r).card : ℝ) * nsq f) :=
    π_r.mean_scale _ _
  rw [hsurf_pull] at hstep1
  -- Step 2: Gain per radius using `step2_gain` at `c_hot / 2` + reserved `(c_hot / 2) * ∑ K_Q` + `c_D * ∑_{A_r} D_pos`
  let t_thresh := min (b / 72) (1 / (64 * rhoStarConst .d2 * s₁ ^ 2))
  let C_t := 4 * c_star * b ^ ((1 : ℝ) / 2) * s₁ * (1 + 3 / t_thresh) * 11
  let C_err := C_t * (4 * ((2 : ℝ) * M + 1) ^ 2 + 1 + 2 * s₁ ^ 2) * δ_out +
    cw_base * ((2 : ℝ) * M + 1) ^ 2 * δ_β
  have hstep2_per : ∀ r : Radii M, 0 < π_r.weight r →
      4 * c_star * b ^ ((1 : ℝ) / 2) * s₁ * D.complexPayment J u f +
        cw_eff * ∑ Q ∈ (collar .d2 L q M u).filter
          (fun Q => ¬ withinDist .d2 L q u 5 Q ∧ withinDist .d2 L q u (r.1 - 9) Q), g2 Q -
        C_err * D.complexPayment J u f -
        ξ_T * vol .d2 R (Finset.univ : Region .d2 L) ≤
      (1 - δ) * (π_I r).mean (fun I => π_σ.mean (fun σ =>
          (p_rep r σ I).excess W R μ Finset.univ)) +
        c_hot * ∑ Q ∈ hotCubesAt .d2 L q M R C₂ u f r.1, fiveEnergy .d2 R q f Q +
        c_D * ∑ Q ∈ eligibleCubes L q M R C₂ u f r.1, D_pos Q := by
    intro r _
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp r.2
    have hhot_half : 0 < c_hot / 2 := half_pos hc_hot
    have hs2 := step2_gain (d := .d2) D W K hJ hR_eq hR1 hw1 hRq h21 hb_pos hb1 hC₂ hC_β hC_hz
      hc_T hc_pay hc_cell hhot_half hδ_nn hδ_half hδ_out_nn hδ_β_nn hξ_T
      hr_lo (by omega : r.1 + 10 ≤ M) hf hnsq (hhot r).2 hT hσ
      (hcol r).interior_loc (hcol r).prop_one2_preserves (by
        have h10 : 16 * ((3 : ℝ) ^ Dim.d2.toNat + 1) = 160 := by norm_num [Dim.toNat]
        have h11 : (3 : ℝ) ^ Dim.d2.toNat + 2 = 11 := by norm_num [Dim.toNat]
        rw [h10, h11]; exact hs₁_hot)
    -- Rewrite dimensional constants in `hs2`
    have hdim_160 : 16 * ((3 : ℝ) ^ Dim.d2.toNat + 1) = 160 := by norm_num [Dim.toNat]
    have hdim_968 : 8 * (11 : ℝ) ^ Dim.d2.toNat = 968 := by norm_num [Dim.toNat]
    have hdim_11 : (3 : ℝ) ^ Dim.d2.toNat + 2 = 11 := by norm_num [Dim.toNat]
    simp only [hd_exp, hd_nat, Nat.add_sub_cancel, pow_one, hdim_160, hdim_968, hdim_11] at hs2
    set F_r := (collar .d2 L q M u).filter (withinDist .d2 L q u (r.1 - 9))
    set F_r_far := (collar .d2 L q M u).filter fun Q =>
      ¬ withinDist .d2 L q u 5 Q ∧ withinDist .d2 L q u (r.1 - 9) Q
    set Yz := hotZone .d2 L q M R C₂ u f r.1
    set Yr := hotCubesAt .d2 L q M R C₂ u f r.1
    set Ar := eligibleCubes L q M R C₂ u f r.1
    -- Split `cw_eff * ∑_{F_r_far} g2 Q` into `Q ∈ Yz` (capped by `2 s₁²`, paid by `(c_hot/2) ∑_{Yr} K_Q`)
    -- and `Q ∉ Yz` (i.e. `Q ∈ Ar`, where `g2 Q ≤ g1 Q + D_pos Q`)!
    have hsplit_g2 :
        cw_eff * ∑ Q ∈ F_r_far, g2 Q ≤
          cw_base * ∑ Q ∈ F_r, g1 Q +
          (c_hot / 2) * ∑ Q ∈ Yr, fiveEnergy .d2 R q f Q +
          c_D * ∑ Q ∈ Ar, D_pos Q := by
      have hper_Q : ∀ Q ∈ F_r_far,
          cw_eff * g2 Q ≤
            cw_base * g1 Q +
            (if Q ∈ Yz then cw_eff * (2 * s₁ ^ 2) else 0) +
            (if Q ∉ Yz then c_D * D_pos Q else 0) := by
        intro Q _
        have hg1_nn : 0 ≤ g1 Q :=
          pairedCharge_nonneg W hR_pos D.positive K η C₂ π_σ p_trunc hσ.beta_nonneg f Q
        by_cases hQ : Q ∈ Yz
        · rw [if_pos hQ, if_neg (not_not.mpr hQ), add_zero]
          have hcap : g2 Q ≤ 2 * s₁ ^ 2 := by
            have hc := pairedCharge2D_le_two_vol (q := q) W K η C₂ π_σ p_trunc β D_pos f Q
            rw [← hs₁_eq, hnsq, mul_one] at hc; exact hc
          have h1 := mul_le_mul_of_nonneg_left hcap hcw_eff_pos.le
          have h2 : 0 ≤ cw_base * g1 Q := mul_nonneg hcw_base_pos.le hg1_nn
          linarith
        · rw [if_neg hQ, if_pos hQ, add_zero]
          have hadd := pairedCharge2D_le_add (q := q) W K η C₂ (by linarith) π_σ p_trunc β D_pos hD_nn f Q
          have h1 : cw_eff * g2 Q ≤ cw_eff * g1 Q + cw_eff * D_pos Q := by
            have := mul_le_mul_of_nonneg_left hadd hcw_eff_pos.le; linarith
          have h2 : cw_eff * g1 Q ≤ cw_base * g1 Q :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hg1_nn
          have h3 : cw_eff * D_pos Q ≤ c_D * D_pos Q :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (hD_nn Q)
          linarith
      have hsum_Q := Finset.sum_le_sum hper_Q
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_Q
      have hFr_mono : cw_base * ∑ Q ∈ F_r_far, g1 Q ≤ cw_base * ∑ Q ∈ F_r, g1 Q := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hcw_base_pos.le
        · intro Q hQ
          obtain ⟨hQc, _, hle⟩ := Finset.mem_filter.mp hQ
          exact Finset.mem_filter.mpr ⟨hQc, hle⟩
        · intro Q _ _
          exact pairedCharge_nonneg W hR_pos D.positive K η C₂ π_σ p_trunc hσ.beta_nonneg f Q
      have hAr_eq : ∑ Q ∈ F_r_far, (if Q ∉ Yz then c_D * D_pos Q else 0) = c_D * ∑ Q ∈ Ar, D_pos Q := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]; rfl
      -- Pay the `Yz` term using the reserved `(c_hot / 2) * ∑_{Yr} K_Q`:
      have hYz_pay : ∑ Q ∈ F_r_far, (if Q ∈ Yz then cw_eff * (2 * s₁ ^ 2) else 0) ≤
          (c_hot / 2) * ∑ Q ∈ Yr, fiveEnergy .d2 R q f Q := by
        have hsub_Yz : (F_r_far.filter fun Q => Q ∈ Yz) ⊆ Yz := fun _ h => (Finset.mem_filter.mp h).2
        have hYz_card : (Yz.card : ℝ) ≤ 121 * (Yr.card : ℝ) := by
          have hnat : Yz.card ≤ Yr.card * 11 ^ Dim.d2.toNat := by
            refine Finset.card_biUnion_le.trans ?_
            simpa using Finset.sum_le_sum (s := Yr) fun Q _ =>
              neighborhood_card (d := .d2) (L := L) (q := q) (r := 5) Q
          have hc : (Yz.card : ℝ) ≤ (Yr.card : ℝ) * (11 : ℝ) ^ Dim.d2.toNat := by exact_mod_cast hnat
          norm_num [Dim.toNat] at hc
          linarith
        have hYr_sum : (Yr.card : ℝ) * (C₂ * s₁ ^ 2) ≤ ∑ Q ∈ Yr, fiveEnergy .d2 R q f Q := by
          have h1 : ∑ _Q ∈ Yr, (C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq f) ≤
              ∑ Q ∈ Yr, fiveEnergy .d2 R q f Q :=
            Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2
          rw [← hs₁_eq, hnsq, mul_one, Finset.sum_const, nsmul_eq_mul] at h1
          exact h1
        have hcw_hot : cw_eff ≤ ((c_hot / 2) * C₂) / 968 :=
          (min_le_left _ _).trans (min_le_right _ _)
        calc ∑ Q ∈ F_r_far, (if Q ∈ Yz then cw_eff * (2 * s₁ ^ 2) else 0)
            = ((F_r_far.filter fun Q => Q ∈ Yz).card : ℝ) * (cw_eff * (2 * s₁ ^ 2)) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Yz.card : ℝ) * ((((c_hot / 2) * C₂) / 968) * (2 * s₁ ^ 2)) :=
              mul_le_mul (by exact_mod_cast Finset.card_le_card hsub_Yz)
                (mul_le_mul_of_nonneg_right hcw_hot (by positivity))
                (by positivity) (by positivity)
          _ ≤ (121 * (Yr.card : ℝ)) * ((((c_hot / 2) * C₂) / 968) * (2 * s₁ ^ 2)) :=
              mul_le_mul_of_nonneg_right hYz_card (by positivity)
          _ = (c_hot / 8) * ((Yr.card : ℝ) * (C₂ * s₁ ^ 2)) := by ring
          _ ≤ (c_hot / 2) * ((Yr.card : ℝ) * (C₂ * s₁ ^ 2)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (c_hot / 2) * ∑ Q ∈ Yr, fiveEnergy .d2 R q f Q :=
              mul_le_mul_of_nonneg_left hYr_sum (by positivity)
      linarith [hsum_Q, hFr_mono, hAr_eq, hYz_pay]
    dsimp only [s₁, c_star, cw_base, t_thresh, C_t, C_err, g1, g2, F_r, F_r_far, Yr, Ar] at hs2 hsplit_g2 ⊢
    linarith [hs2, hsplit_g2]
  have hstep2_mean := π_r.mean_le hstep2_per
  simp only [sub_eq_add_neg, Law.mean_add, Law.mean_const] at hstep2_mean
  -- Step 3a: Surface boundary + C_red3 * M² Pay absorption (first copy of `c_star b^{1/2} s₁ Pay`)
  have hstep3_surf :
      (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + 2 * A / R) * s₁ *
          π_r.mean (fun r => ((B_r r).card : ℝ) * nsq f) +
        C_red3 * (M : ℝ) ^ 2 * D.complexPayment J u f ≤
      c_star * b ^ ((1 : ℝ) / 2) * s₁ * D.complexPayment J u f := by
    have hmb := mean_collarBoundary_mul_nsq_le D hJ u f hM
    have hcoeff_nn : 0 ≤ (2 * C₁ * (1 / w + b) + 4 * C_red2 / s₁ + 2 * A / R) * s₁ := by
      positivity
    have h1 := mul_le_mul_of_nonneg_left hmb hcoeff_nn
    have h2 := mul_le_mul_of_nonneg_right hsurf_abs
      (show 0 ≤ s₁ * D.complexPayment J u f by positivity)
    have hrew : (C_red3 * (M : ℝ) ^ 2 / s₁) * (s₁ * D.complexPayment J u f) =
        C_red3 * (M : ℝ) ^ 2 * D.complexPayment J u f := by field_simp [hs₁_pos.ne']
    dsimp only [π_r, B_r, s₁, c_star] at h1 h2 hrew ⊢
    linarith [h1, h2, hrew]
  -- Step 3b: Dyadic collar charge absorption + outer tail (second copy),
  -- restricting `g2` to `¬ withinDist 5` (every `Q ∈ B_r` for `r ≥ 10` has `dist(Q) ≥ 7 ≥ 6`).
  have hstep3_charge :
      π_r.mean (fun r => (Cw / s₁) * ∑ Q ∈ B_r r, g2 Q) ≤
        π_r.mean (fun r => cw_eff *
          ∑ Q ∈ (collar .d2 L q M u).filter
            (fun Q => ¬ withinDist .d2 L q u 5 Q ∧ withinDist .d2 L q u (r.1 - 9) Q), g2 Q) +
        c_star * b ^ ((1 : ℝ) / 2) * s₁ * D.complexPayment J u f := by
    let g2_far : Sites .d2 L → ℝ := fun Q => if ¬ withinDist .d2 L q u 5 Q then g2 Q else 0
    have hg_nn : ∀ a, 0 ≤ g2_far a := fun a => by
      dsimp only [g2_far]
      by_cases h5 : withinDist .d2 L q u 5 a
      · simp [h5]
      · simp only [h5, not_false_eq_true, ↓reduceIte]
        exact pairedCharge2D_nonneg W hR_pos D.positive K η C₂ π_σ p_trunc hσ.beta_nonneg hD_nn f a
    have hg_cap : ∀ a ∈ collar .d2 L q M u, g2_far a ≤ 2 * width .d2 J q ^ Dim.d2.toNat * nsq f := by
      intro a _
      dsimp only [g2_far]
      by_cases h5 : withinDist .d2 L q u 5 a
      · simp only [h5, not_true_eq_false, ↓reduceIte]
        have := nsq_nonneg f; positivity
      · simp only [h5, not_false_eq_true, ↓reduceIte]
        have hc := pairedCharge2D_le_two_vol (q := q) W K η C₂ π_σ p_trunc β D_pos f a
        rwa [← hs₁_eq] at hc
    have hch := mean_collarBoundary_charge_absorb D hJ hCw hcw_eff_pos.le u f hM
      g2_far hg_nn hg_cap hcharge_abs
    have htail := mul_le_mul_of_nonneg_right htail_abs
      (show 0 ≤ s₁ * D.complexPayment J u f by positivity)
    simp only [hd_nat] at hch
    have hlhs_eq :
        π_r.mean (fun r => (Cw / s₁) * ∑ Q ∈ B_r r, g2 Q) =
        π_r.mean (fun r => (Cw / s₁) * ∑ Q ∈ B_r r, g2_far Q) := by
      refine congrArg π_r.mean (funext fun r => congrArg ((Cw / s₁) * ·) ?_)
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hr10 : 10 ≤ r.1 := (Finset.mem_Icc.mp r.2).1
      have hfar : ¬ withinDist .d2 L q u (r.1 - 4) Q :=
        (collarBoundary_outerRegion_dist D.positive D.divides u (by omega) hQ).2
      have hfar5 : ¬ withinDist .d2 L q u 5 Q :=
        fun h5 => hfar (withinDist_mono (by omega : 5 ≤ r.1 - 4) h5)
      simp [g2_far, hfar5]
    have hrhs_eq :
        π_r.mean (fun r => cw_eff *
          ∑ Q ∈ (collar .d2 L q M u).filter (withinDist .d2 L q u (r.1 - 9)), g2_far Q) =
        π_r.mean (fun r => cw_eff *
          ∑ Q ∈ (collar .d2 L q M u).filter
            (fun Q => ¬ withinDist .d2 L q u 5 Q ∧ withinDist .d2 L q u (r.1 - 9) Q), g2 Q) := by
      refine congrArg π_r.mean (funext fun r => congrArg (cw_eff * ·) ?_)
      dsimp only [g2_far]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Q; simp only [Finset.mem_filter]; tauto
    rw [hlhs_eq]
    dsimp only [π_r, B_r, s₁, c_star, cw_eff, g2] at hch htail hrhs_eq ⊢
    rw [← hrhs_eq]
    linarith [hch, htail]
  -- Step 3c: Small-`δ` active/truncation absorption (third copy)
  have hstep3_delta :
      C_red1 * δ * s₁ ^ 2 * cubeWeight D J f (active .d2 L q M u) +
        C_err * D.complexPayment J u f ≤
      c_star * b ^ ((1 : ℝ) / 2) * s₁ * D.complexPayment J u f := by
    have hact := active_cubeWeight_le D hJ hb1 hf
    simp only [hd_nat] at hact
    have h1 := mul_le_mul_of_nonneg_left hact (show 0 ≤ C_red1 * δ * s₁ ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hdelta_abs hpay_nn
    dsimp only [s₁, c_star, cw_base, t_thresh, C_t, C_err] at h1 h2 ⊢
    linarith [h1, h2]
  have hvol_add :
      (ξ_glue + ξ_red + ξ_one) * vol .d2 R (Finset.univ : Region .d2 L) +
        ξ_T * vol .d2 R (Finset.univ : Region .d2 L) =
      (ξ_glue + ξ_red + ξ_one + ξ_T) * vol .d2 R (Finset.univ : Region .d2 L) := by ring
  dsimp only [π_r, B_r, s₁, c_star, g2] at hstep1 hstep2_mean hstep3_surf hstep3_charge hstep3_delta ⊢
  linarith only [hstep1, hstep2_mean, hstep3_surf, hstep3_charge, hstep3_delta, hvol_add]

end PlanarStep123
end WeakExchange.Absorb.ZCase
