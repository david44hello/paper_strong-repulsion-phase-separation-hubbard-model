-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ChargeSum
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

def Payment (q : ℕ) (R w b a c C₂ P ξ : ℝ) (O : Region .d3 L)
    (β : Sites .d3 L → ℝ) (f : CWave .d3 L) (inside : ℝ) : Prop :=
  let s := (q:ℝ)/R
  let γ := ZCase.stateGamma .d3 R C₂ q β f
  (-P) * vol .d3 R O - ξ * vol .d3 R (Finset.univ : Region .d3 L) -
    collarPayment .d3 s w b a c (collarBoundary .d3 q O) (fun z => min (γ z) (s^3)) ≤ inside

lemma empty_value (ha : Z.Admissible J C₀ ε) (hL : 2*Z.range < L) (ht : IsEvenTorusSize L)
    (aZ R μ : ℝ) (g : TJConf (V .d3 L) → ℝ) (ψ : Vec .d3 L) :
    surfaceZ Z aZ R μ ∅ g ψ = 0 := by
  have h0 : Spin.localZ Z (∅ : Region .d3 L) ψ = 0 := by
    simp [Spin.localZ,term_empty_eq_zero ha hL ht,expect]
  simp [surfaceZ,h0,vol,surfaceEnergy,kinetic,bonds,singlets,occupation]

lemma trivial_surface (hq : 2 ≤ q) (D : Grid .d3 L q) (hp : CellParams L m l)
    (hl : 8*l ≤ q) (ha : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (aZ μ p : ℝ) (hξ : 0 < ξ) (hR : 0 < R)
    (g : TJConf (V .d3 L) → ℝ) (ψ : Vec .d3 L)
    (hmin : (-p-ξ) * vol .d3 R (Finset.univ : Region .d3 L) ≤ surfaceZ Z aZ R μ Finset.univ g ψ)
    (O : Region .d3 L) (ho : ¬ (O.Nonempty ∧ Oᶜ.Nonempty)) :
    let π := Exterior.law hq m l O
    (-p) * vol .d3 R O - ξ * vol .d3 R (Finset.univ : Region .d3 L) ≤
      π.mean (fun I => surfaceZ Z aZ R μ I g ψ) := by
  intro π
  rw [← π.mean_const (-p * _ - _)]
  refine π.mean_le fun I hi => ?_
  obtain ⟨h₁,h₂⟩ := Exterior.snapped_loc hp hl (Nat.le_of_dvd (NeZero.pos L) D.divides) hi
  by_cases h : O.Nonempty
  · have he : Oᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hn => ho ⟨h,hn⟩)
    have hI : Iᶜ = ∅ := by simpa [he,WeakExchange.thicken] using h₂
    have he' : O = Finset.univ := by simpa using congrArg (fun X : Region .d3 L => Xᶜ) he
    have hI' : I = Finset.univ := by simpa using congrArg (fun X : Region .d3 L => Xᶜ) hI
    rw [he',hI',← sub_mul]
    exact hmin
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hI : I = ∅ := by simpa [he,WeakExchange.thicken] using h₁
    rw [he,hI,empty_value ha hL ht]
    have hv := volume_pos .d3 L hR
    rw [show vol .d3 R (∅ : Region .d3 L) = 0 by simp [vol],mul_zero]
    exact sub_le_self _ (mul_nonneg hξ.le hv.le)

end Marginal.Reference

end FixedU
