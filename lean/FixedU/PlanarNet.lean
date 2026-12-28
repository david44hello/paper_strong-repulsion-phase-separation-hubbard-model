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
namespace Marginal.Square
variable {δ : ℝ}
variable {L q r l m M : ℕ} [NeZero L] {R w b J C C₀ C₂ ς ζ η τ μ aZ ε p ξ a c : ℝ}
  {u : Sites .d2 L → Kind} {f : CWave .d2 L}
  {g : TJConf (V .d2 L) → ℝ} {ψ : Vec .d2 L} {Z : Perturbation .d2}

open Flex
def planarNet {L q : ℕ} [NeZero L] (D : Grid .d2 L q) (J R m δ ξ : ℝ) (M : ℕ) (u : Sites .d2 L → Kind)
    (g : CWave .d2 L) (π : Law (Region .d2 L)) :=
  π.mean (fun I => activeExterior .d2 R (R^2*m) Iᶜ (Outside.nonVoidZone .d2 L q u) g) -
    δ*((q:ℝ)/R)^2 * ZCase.cubeWeight D J g (active .d2 L q M u) -
    ξ*vol .d2 R (Finset.univ : Region .d2 L)

def Payment (q : ℕ) (R w b a c C₂ P ξ : ℝ) (O : Region .d2 L)
    (β Δ : Sites .d2 L → ℝ) (f : CWave .d2 L) (inside : ℝ) : Prop :=
  let s := (q:ℝ)/R
  let γ := ZCase.stateGamma .d2 R C₂ q β f
  (-P) * vol .d2 R O - ξ * vol .d2 R (Finset.univ : Region .d2 L) -
    collarPayment .d2 s w b a c (collarBoundary .d2 q O) (fun z => min (γ z + Δ z) (s^2)) ≤ inside

lemma fock_fits (D : Grid .d2 L q) (hψ : ψ ∈ projectedSpace (V .d2 L))
    (hg : IsLocalGauge (torusGraph 2 L) g)
    (hf : D.complexAllowed J b M u (LocalGauge.gauged g ψ)) :
    ∀ X, ψ X ≠ 0 → ∀ a ∈ corners .d2 L q, D.fits J b (u a) a (vacant (d := .d2) X) := by
  intro X hn a ha
  have hnd : NoDouble X := by_contra fun h => hn (hψ X h)
  obtain ⟨η,rfl⟩ := exists_emb_of_noDouble hnd
  rw [vac_emb]
  refine hf.1 η ?_ a ha
  have ht : g η ≠ 0 := fun he => by have := hg.sq_one η; simp [he] at this
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) hn

lemma diagonal_eq (D : Grid .d2 L q) (hg : IsLocalGauge (torusGraph 2 L) g) (ψ : Vec .d2 L)
    (S : Region .d2 L) :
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
theorem net_valid (D : Grid .d2 L q) (π : Law (Region .d2 L))
    (hg : IsLocalGauge (torusGraph 2 L) g) (hj : 0 < J) (hR : 0 < R)
    (hδ : 0 < δ) (hu : nsq (LocalGauge.gauged g ψ) = 1)
    (hloc : ∀ I, 0 < π.weight I → Iᶜ ⊆ WeakExchange.thicken .d2 (2*(q:ℝ))
      (outerRegion .d2 L q u r)ᶜ) (hrM : r + 10 ≤ M)
    (cut : π.mean (fun I => surfaceZ Z aZ R μ I g ψ +
        activeGrand .d2 R μ Iᶜ (Outside.nonVoidZone .d2 L q u) (LocalGauge.gauged g ψ) -
        (boundary .d2 L I).card / R^Dim.d2.toNat) -
      δ*((q:ℝ)/R)^2 * Outside.cubeWeight D J (magnitudes ψ) (Outside.extNonVoidCubes .d2 L q π u) -
      ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤ localGrandZ Z aZ R μ Finset.univ g ψ) :
    let f := LocalGauge.gauged g ψ
    π.mean (fun I => surfaceZ Z aZ R μ I g ψ) + planarNet D J R μ δ ξ M u f π -
      π.mean (fun I => (boundary .d2 L I).card * nsq f / R^Dim.d2.toNat) ≤
      localGrandZ Z aZ R μ Finset.univ g ψ := by
  intro f
  have he (I : Region .d2 L) : activeGrand .d2 R μ Iᶜ (Outside.nonVoidZone .d2 L q u) f =
      Flex.activeExterior .d2 R (R^2*μ) Iᶜ (Outside.nonVoidZone .d2 L q u) f := by
    change nsq f = 1 at hu
    unfold activeGrand Flex.activeExterior vol
    rw [hu,mul_one]
    ring
  have hsub := Exterior.ext_nonvoid D hloc (by omega : r + 3 ≤ M)
  have hweight := mul_le_mul_of_nonneg_left (ZCase.cubeWeight_mono D (J := J)
    hj f hsub) (show 0 ≤ δ*((q:ℝ)/R)^2 by positivity)
  rw [diagonal_eq D hg, Flex.mean_sub, Law.mean_add] at cut
  change nsq f = 1 at hu
  change π.mean (fun I => surfaceZ Z aZ R μ I g ψ) + π.mean (fun I =>
    activeGrand .d2 R μ Iᶜ (Outside.nonVoidZone .d2 L q u) f) - _ - _ - _ ≤ _ at cut
  simp_rw [he] at cut
  simp only [planarNet,hu,mul_one]
  linarith only [cut,hweight]

end Marginal.Square

end FixedU
