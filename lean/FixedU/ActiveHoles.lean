-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ExteriorGrid
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.Outside
variable {d : Dim} {L q : ℕ} [NeZero L] {J b : ℝ}
    {I : Region d L} {u : V d L → Kind} {ψ : Vec d L}

/-- For diagonal observables the absolute values of the amplitudes suffice. -/
def magnitudes (ψ : Vec d L) : Wave d L := fun η => ‖ψ (emb η)‖

lemma mag_mass (hp : ψ ∈ projectedSpace (V d L)) : nsq (magnitudes ψ) = ‖ψ‖^2 := by
  rw [nsq,PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) fun η => ?_
  · have hz : ψ X = 0 := hp X fun hd => hx (exists_emb_of_noDouble hd)
    simp [hz]
  · simp [magnitudes]

lemma mag_occupation (hp : ψ ∈ projectedSpace (V d L)) (A : Region d L) :
    (∑ x ∈ A, vacancyMean (d := d) ψ x) = occupation d A (magnitudes ψ) := by
  rw [← sum_siteOccupation_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold vacancyMean siteOccupation
  symm
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) fun η => ?_
  · have hz : ψ X = 0 := hp X fun hd => hx (exists_emb_of_noDouble hd)
    simp [hz]
  · have he : ((x,0) ∉ emb η ∧ (x,1) ∉ emb η) ↔ η x = none := by
      have hv : x ∈ vacant (d := d) (emb η) ↔ x ∈ holes η := by rw [vac_emb]
      simpa [vacant] using hv
    simp only [he]
    simp [magnitudes]

lemma profile_nonzero (π : Law (Region d L)) (hI : 0 < π.weight I) {x : V d L} (hx : x ∈ Iᶜ) :
    extProfile π x ≠ 0 := by
  have h : 0 < extProfile π x ^ 2 := by
    rw [extProfile_sq,Law.mean]
    refine Finset.sum_pos' (fun T _ => mul_nonneg (π.nonnegative T)
      (by split <;> norm_num)) ⟨I,Finset.mem_univ _,?_⟩
    simpa [hx] using hI
  exact fun he => by simp [he] at h

lemma near_holes (D : Grid d L q) (hq : 2 ≤ q) (hqL : q ≤ L) (hj : 0 < J)
    (π : Law (Region d L)) (hI : 0 < π.weight I)
    (hp : ψ ∈ projectedSpace (V d L))
    (hf : ∀ X, ψ X ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (vacant (d := d) X)) :
    (∑ x ∈ expandTwo (d := d) (Iᶜ ∩ nonVoidZone d L q u), vacancyMean (d := d) ψ x) ≤
      2^d.toNat * rhoStarConst d * width d J q ^ d.toNat *
        cubeWeight D J (magnitudes ψ) (extNonVoidCubes d L q π u) := by
  have hfit : ∀ η, magnitudes ψ η ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (holes η) := by
    intro η hη a ha
    rw [← vac_emb]
    exact hf _ (norm_ne_zero_iff.mp hη) _ ha
  have hsub : expandTwo (d := d) (Iᶜ ∩ nonVoidZone d L q u) ⊆ thicken d 2 Iᶜ := by
    intro y hy
    obtain ⟨x,hx,hyx⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,(Finset.mem_inter.mp hx).1,
      by exact_mod_cast two_near (d := d) hyx⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => vacancy_nonneg ψ x)).trans
  rw [mag_occupation hp]
  exact (occupation_thicken_le_extNonVoidCubes D hqL hj (by norm_num : (0:ℝ) ≤ 2)
    (by exact_mod_cast hq) π (fun _ hx => profile_nonzero π hI hx) hfit).1

end FixedU
