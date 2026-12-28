-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CriticalZ
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface

/-- The slope and pressure inequalities in the paper's scaled variables, with the slope
argument m supplied in the energy units of the original Hamiltonian. -/
theorem slopeZ (d : Dim) {ν C₀ ζ : ℝ} (hn : 0 < ν) (hn' : ν < 1)
    (hC : 0 ≤ C₀) (hz : 0 < ζ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ J : ℝ in 𝓝[>] 0,
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε₀ →
    ∀ e : ℝ → ℝ, HasLimit d (Z.excess J) e →
    ∀ m : ℝ, Supports e (cutoff d J ν) m →
      |polaronR d (4/J)^2 * m - kappaConst d| ≤ ζ/ν ∧
      0 ≤ pressure e (cutoff d J ν) m / J ∧ pressure e (cutoff d J ν) m / J ≤ ζ/ν := by
  let y := rhoStarConst d
  let x := (1-ν)*y
  have hy : 0 < y := Sec1.rhoStarConst_pos d
  have hx := mul_pos (sub_pos.mpr hn') hy
  have hxy : x ≤ y := mul_le_of_le_one_left hy.le (by linarith)
  have hthird : 0 < ζ/3 := by positivity
  obtain ⟨ε,hε,hx'⟩ := scaled_change d hx hxy hthird hC
  obtain ⟨ε',hε',hy'⟩ := scaled_change d hy le_rfl hthird hC
  refine ⟨min ε ε',lt_min hε hε',?_⟩
  filter_upwards [hx',hy',density_small d hy,self_mem_nhdsWithin] with J h1 h2 hcut hj
  change 0 < J at hj
  intro Z ha e he m hm
  have hlo := (abs_le.mp (h1 Z (Perturbation.increase hj ha (min_le_left _ _)) e he)).1
  have hhi := (abs_le.mp (h2 Z (Perturbation.increase hj ha (min_le_right _ _)) e he)).2
  let R := polaronR d (4/J)
  have hs : R^2 * J = J ^ densExp d := by
    unfold R
    rw [length_sq d hj, inv_mul_eq_div, div_eq_iff (by positivity), mul_comm]
    exact (scale_product d hj).symm
  have hmul (u : ℝ) : m * (u * J ^ densExp d) / J = R^2 * m * u := by
    rw [← hs]; field_simp
  have hp : 0 ≤ pressure e (cutoff d J ν) m / J := by
    have h0 := hm 0 ⟨le_rfl,zero_le_one⟩
    rw [excess_zero he] at h0
    exact div_nonneg (by unfold pressure; linarith only [h0]) hj.le
  have hp' : pressure e (cutoff d J ν) m / J =
      R^2*m*x - e (x*J^densExp d) / J := by
    unfold pressure
    rw [sub_div,show cutoff d J ν = x * J ^ densExp d from rfl,hmul]
  have hc : e (x * J ^ densExp d) / J + R^2*m*(y-x) ≤ e (y * J ^ densExp d) / J := by
    have h := div_le_div_of_nonneg_right (hm _ hcut) hj.le
    rw [show cutoff d J ν = x * J ^ densExp d from rfl,← sub_mul,add_div,hmul] at h
    exact h
  have ht := scaled_chords (m := R^2*m) hn hn' hy (Sec1.rhoStar_lt_one d).le
    (show x = (1-ν)*y from rfl) hthird
    (K := kappaConst d) (e₀ := e (x*J^densExp d)/J) (e₁ := e (y*J^densExp d)/J)
    (by linarith only [hlo]) (by linarith only [hhi]) (hp' ▸ hp) hc
  rw [show (3:ℝ)*(ζ/3) = ζ by ring] at ht
  exact ⟨ht.1,hp,hp'.le.trans ht.2⟩

end FixedU
