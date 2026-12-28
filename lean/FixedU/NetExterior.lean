-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.JoinBudget
public import FixedU.RimCover
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage FullCharge Absorb
namespace Marginal.Reference
open RefCells
variable {L q r l m M : ℕ} [NeZero L] {R w b J C C₀ C₂ ς ζ η τ μ aZ ε p ξ a c : ℝ}
  {u : Sites .d3 L → Kind} {f : CWave .d3 L}
  {g : TJConf (V .d3 L) → ℝ} {ψ : Vec .d3 L} {Z : Perturbation .d3}

open Flex
variable {δ : ℝ}

lemma relax_loss {d : Dim} {L : ℕ} [NeZero L] {u : Sites d L → Kind} {f : CWave d L}
    (D : Grid d L q) (K : Cells d L R w) (hR : 0 < R)
    {J b η δ₁ δ₂ : ℝ} {β : Sites d L → ℝ} {ι : Type} [Fintype ι]
    {ν : Law ι} {p t : ι → Pair d L}
    (h : ComplexSpinLaw D (fun _ => K) J b η (C₂+1) 1 (min δ₁ b) δ₂ M u f β ν p t) :
    ComplexSpinLaw D (fun _ => K) J b η C₂ 1 δ₁ δ₂ M u f β ν p t := by
  have h' := ZCase.lower_threshold D K hR h
  exact ⟨h'.beta_nonneg,h'.raw_fits,h'.mean_occ_le,h'.trunc_le_raw,
    fun a ha hk => (h'.outside_le a ha hk).trans (min_le_left _ _),h'.beta_le⟩



lemma fock_fits (D : Grid .d3 L q) (hψ : ψ ∈ projectedSpace (V .d3 L))
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hf : D.complexAllowed J b M u (LocalGauge.gauged g ψ)) :
    ∀ X, ψ X ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (vacant (d := .d3) X) := by
  intro X hn a ha
  have hnd : NoDouble X := by_contra fun h => hn (hψ X h)
  obtain ⟨η,rfl⟩ := exists_emb_of_noDouble hnd
  rw [vac_emb]
  refine hf.1 η ?_ a ha
  have ht : g η ≠ 0 := fun he => by have := hg.sq_one η; simp [he] at this
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) hn

lemma diagonal_eq (D : Grid .d3 L q) (hg : IsLocalGauge (torusGraph 3 L) g) (ψ : Vec .d3 L)
    (S : Region .d3 L) :
    Outside.cubeWeight D J (magnitudes ψ) S =
      ZCase.cubeWeight D J (LocalGauge.gauged g ψ) S := by
  rw [← ZCase.weight_eq]
  have he : magnitudes ψ = normWave (LocalGauge.gauged g ψ) := by
    funext η
    have hnorm : |g η| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      (by rw [sq_abs,sq,one_pow]; exact hg.sq_one η)
    simp only [magnitudes,normWave,LocalGauge.gauged,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,hnorm,one_mul]
  rw [he]

set_option maxHeartbeats 850000 in
theorem net_valid (D : Grid .d3 L q) (π : Law (Region .d3 L))
    (hg : IsLocalGauge (torusGraph 3 L) g) (hj : 0 < J) (hR : 0 < R)
    (hδ : 0 < δ) (hu : nsq (LocalGauge.gauged g ψ) = 1)
    (hloc : ∀ I, 0 < π.weight I → Iᶜ ⊆ WeakExchange.thicken .d3 (2*(q:ℝ))
      (outerRegion .d3 L q u r)ᶜ) (hrM : r + 10 ≤ M)
    (cut : π.mean (fun I => surfaceZ Z aZ R μ I g ψ +
        activeGrand .d3 R μ Iᶜ (Outside.nonVoidZone .d3 L q u) (LocalGauge.gauged g ψ) -
        (boundary .d3 L I).card / R^Dim.d3.toNat) -
      δ*((q:ℝ)/R)^3 * Outside.cubeWeight D J (magnitudes ψ) (Outside.extNonVoidCubes .d3 L q π u) -
      ξ * vol .d3 R (Finset.univ : Region .d3 L) ≤ localGrandZ Z aZ R μ Finset.univ g ψ) :
    let f := LocalGauge.gauged g ψ
    π.mean (fun I => surfaceZ Z aZ R μ I g ψ) + net D J R μ δ ξ M u f π -
      π.mean (fun I => (boundary .d3 L I).card * nsq f / R^Dim.d3.toNat) ≤
      localGrandZ Z aZ R μ Finset.univ g ψ := by
  intro f
  have he (I : Region .d3 L) : activeGrand .d3 R μ Iᶜ (Outside.nonVoidZone .d3 L q u) f =
      Flex.activeExterior .d3 R (R^2*μ) Iᶜ (Outside.nonVoidZone .d3 L q u) f := by
    change nsq f = 1 at hu
    unfold activeGrand Flex.activeExterior vol
    rw [hu,mul_one]
    ring
  have hsub := Exterior.ext_nonvoid D hloc (by omega : r + 3 ≤ M)
  have hweight := mul_le_mul_of_nonneg_left (ZCase.cubeWeight_mono D (J := J)
    hj f hsub) (show 0 ≤ δ*((q:ℝ)/R)^3 by positivity)
  rw [diagonal_eq D hg, Flex.mean_sub, Law.mean_add] at cut
  change nsq f = 1 at hu
  change π.mean (fun I => surfaceZ Z aZ R μ I g ψ) + π.mean (fun I =>
    activeGrand .d3 R μ Iᶜ (Outside.nonVoidZone .d3 L q u) f) - _ - _ - _ ≤ _ at cut
  simp_rw [he] at cut
  simp only [net,hu,mul_one]
  linarith only [cut,hweight]

end Marginal.Reference

end FixedU
