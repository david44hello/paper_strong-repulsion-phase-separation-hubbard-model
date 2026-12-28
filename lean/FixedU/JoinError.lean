-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.JoinAverage
public import FixedU.ShiftedScale
public import FixedU.Reference
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

open GluePrice GlueAverage FullCharge CellSurface

variable {d : Dim} {L q b l : ℕ} [NeZero L] {J C₀ ε p aZ m R w ς ζ η : ℝ}

def allowance (d : Dim) (w : ℝ) := 1 / (10 * shellCoeff d * w^2)

lemma allowance_pos (d : Dim) (hw : 0 < w) : 0 < allowance d w := by
  have := shellCoeff_pos d
  unfold allowance
  positivity

lemma geometric_cost (d : Dim) (hw : 0 < w) (hR : 0 < R)
    (hbig : 2 * totalBoundary d C₀ 1 * w ≤ R) (he : ε ≤ 1) :
    totalBoundary d C₀ ε / R + 5 * allowance d w * shellCoeff d * w ≤ 1/w := by
  have h : totalBoundary d C₀ ε ≤ totalBoundary d C₀ 1 := by
    have hn : 0 ≤ bondCoeff d := by unfold bondCoeff; positivity
    unfold totalBoundary Spin.stripCharge
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) hn
  have h₁ : totalBoundary d C₀ ε / R ≤ 1/(2*w) := by
    rw [div_le_div_iff₀ hR (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h hw.le,hbig]
  have h₂ : 5 * allowance d w * shellCoeff d * w = 1/(2*w) := by
    have hs := shellCoeff_pos d
    unfold allowance
    field_simp
    ring
  linarith only [h₁,h₂,show 1/(2*w) + 1/(2*w) = 1/w by ring]

lemma replace_pressure {u v P Q ξ δ A c E T : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hc : c ≤ 1/w) (hA : 0 ≤ A)
    (hd : 0 ≤ δ) (hδ : δ ≤ ξ/2) (hp : |Q-P| ≤ δ)
    (h : -Q*u - δ*v ≤ E + T + c*A) :
    -P*u - ξ*v - 1/w * A ≤ E + T := by
  linarith only [h,mul_le_mul_of_nonneg_right (abs_le.mp hp).2 hu,
    mul_le_mul_of_nonneg_left hv hd,mul_le_mul_of_nonneg_right hc hA,
    mul_le_mul_of_nonneg_right hδ (hu.trans hv)]

lemma pure_mixture {g : TJConf (V d L) → ℝ} {ψ : Vec d L} {h : ℕ}
    (hh : h ≤ torusSites d L) (hp : ψ ∈ sectorP d L h) (hu : ‖ψ‖ = 1) :
    SectorMixture (amplitudes g (Recorded.pure ψ hp.1 hu).ψ) := by
  have hc : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  have h1 : h ≤ Fintype.card (V d L) := hc.symm ▸ hh
  have h2 : ψ ∈ electronSector _ (Fintype.card (V d L) - h) := by rw [hc]; exact hp.2
  exact fun _ => ⟨h,fun η hn => LocalGauge.suppOn_gauged (g := g) h1 h2 η hn⟩

end Marginal

end FixedU
