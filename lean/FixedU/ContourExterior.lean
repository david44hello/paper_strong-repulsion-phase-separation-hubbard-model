-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SmallRate
public import FixedU.SurfaceMinimum
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.Outside

/-- Uniform replacement of the exterior in the contour inequality.
The remaining exterior term has the old background only on active cells.
The measure on the interface is arbitrary subject to the collar condition. -/
theorem contour_exterior (d : Dim) {C₀ δ : ℝ} (hc : 0 ≤ C₀) (hd : 0 < δ) :
    ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 1 ≤ R₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
    ∀ J : ℝ, 0 < J → R₀ ≤ polaronR d (4/J) →
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε →
    let R := polaronR d (4/J)
    let r := max 1 Z.range
    ∃ aZ, Spin.ExchangeLimit Z J aZ ∧ |aZ - exchangeDensity d.toNat| ≤ ε ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ q : ℕ, 2 ≤ q → R ≤ q → 4*q ≤ L → ∀ D : Grid d L q,
    ∀ b m : ℝ, ∀ u : V d L → Kind, ∀ ψ ∈ projectedSpace (V d L), ‖ψ‖ = 1 →
    (∀ X, ψ X ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (vacant (d := d) X)) →
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
    ∀ π : Law (Region d L),
      (∀ I, 0 < π.weight I → Spin.edgeStrip (d := d) r Iᶜ ⊆ nonVoidZone d L q u) →
      π.mean (fun I => surfaceZ Z aZ R m I g ψ +
        activeGrand d R m Iᶜ (nonVoidZone d L q u) (LocalGauge.gauged g ψ) -
        (boundary d L I).card / R^d.toNat) -
      δ * width d J q ^ d.toNat * cubeWeight D J (magnitudes ψ) (extNonVoidCubes d L q π u) -
      η * vol d R (Finset.univ : Region d L) ≤ localGrandZ Z aZ R m Finset.univ g ψ := by
  obtain ⟨ε₀,R₀,he₀,hr₀,hsmall⟩ := grid_small d hc hd
  refine ⟨ε₀,R₀,he₀,hr₀,?_⟩
  intro ε he he' J hj hlarge Z hz R r
  have hR : 1 ≤ R := hr₀.trans hlarge
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hlen : (r:ℝ) ≤ Real.sqrt R := by
    rw [show r = max 1 Z.range from rfl,Nat.cast_max,Nat.cast_one]
    exact max_le (Real.one_le_sqrt.mpr hR) hz.1
  obtain ⟨aZ,ha,hb,h⟩ := exterior_bound hz hj hc he hR
  refine ⟨aZ,ha,hb,?_⟩
  intro η hη
  filter_upwards [h η hη] with L hL
  intro inst ht q hq hqR h4 D b m u ψ hp h1 hf g hg π hcov
  have hrq : r ≤ q := by
    exact_mod_cast hlen.trans ((Real.sqrt_le_iff.mpr ⟨hr.le,by nlinarith⟩).trans hqR)
  have hδ := hsmall ε he he' R hlarge q r hqR hlen
  have hn : nsq (LocalGauge.gauged g ψ) = 1 := by rw [LocalGauge.nsq_gauged hg.sq_one hp,h1,one_pow]
  have hf' := void_zone D hf
  rw [sub_le_iff_le_add,sub_le_iff_le_add,← π.mean_const
    (localGrandZ Z aZ R m Finset.univ g ψ + _ + _)]
  apply π.mean_le
  intro I hi
  have hext := hL ht g hg Iᶜ (nonVoidZone d L q u) (hcov I hi) ψ hp h1 (hf' Iᶜ) m
  have hcost := (loss_grid D hq h4 (le_max_left 1 Z.range) hrq hj hc he π hi hp h1 hf
    (hcov I hi)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ
      (by unfold width; positivity)) (cubeWeight_nonneg D hj _ _))
  have hcut := grand_cutZ Z aZ R m hr I g ψ
  rw [hn,mul_one] at hcut
  have hsurf : surfaceZ Z aZ R m I g ψ ≤ localGrandZ Z aZ R m I g ψ := by
    have ha' := Sec1.exchangeDensity_pos d
    have hd' := Sec1.dim_toReal_pos d
    rw [surface_local ht,hn]
    exact sub_le_self _ (by positivity)
  unfold R r at *
  linarith only [hsurf,hext,hcut,hcost]

end FixedU
