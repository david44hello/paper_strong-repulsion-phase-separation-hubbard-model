-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Stable
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {J x m η : ℝ} {Z : Perturbation d} {e : ℝ → ℝ}

def canonicalCost (Z : Perturbation d) (J m : ℝ) (L h : ℕ) :=
  Z.excess J L h - m * holeDensity d L h

lemma canonical_lower (he : HasLimit d (Z.excess J) e)
    (hs : Supports e x m) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      -pressure e x m - η ≤ canonicalCost Z J m L h := by
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have hseq (n : ℕ) : ∃ L h : ℕ, n ≤ L ∧ IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
      canonicalCost Z J m L h < -pressure e x m - η := by
    obtain ⟨L,hf,hl⟩ := (hbad.and_eventually (eventually_ge_atTop n)).exists
    push Not at hf
    obtain ⟨hev,h,hh,hu⟩ := hf
    exact ⟨L,h,hl,hev,hh,hu⟩
  choose L h hbig hev hh hstrict using hseq
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hmem (i : ℕ) : holeDensity d (L i) (h i) ∈ Set.Icc (0:ℝ) 1 := by
    have hL : 0 < L i := by have := (hev i).1; omega
    have hv : (0:ℝ) < torusSites d (L i) := by unfold torusSites; positivity
    exact ⟨div_nonneg (Nat.cast_nonneg _) hv.le,(div_le_one hv).mpr (by exact_mod_cast hh i)⟩
  obtain ⟨y,hy,φ,hφ,hd⟩ := isCompact_Icc.tendsto_subseq hmem
  have hlim := he y hy (L ∘ φ) (h ∘ φ)
    (fun i => ⟨hev _,hh _⟩) (ht.comp hφ.tendsto_atTop) hd
  have hle : e y - m*y ≤ -pressure e x m - η :=
    le_of_tendsto (hlim.sub (hd.const_mul m)) (Eventually.of_forall fun i => (hstrict (φ i)).le)
  unfold pressure at hle
  linarith only [hle,hs y hy,hη]

lemma canonical_trial (he : HasLimit d (Z.excess J) e)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L →
    ∃ h ≤ torusSites d L, holeDensity d L h ≤ x ∧ x - η ≤ holeDensity d L h ∧
      canonicalCost Z J m L h ≤ -pressure e x m + η := by
  have hh := he x hx side (rounded d x) (fun n => ⟨side_size n,rounded_le d hx n⟩)
    side_top (density_rounded d hx.1)
  have hd := density_rounded d hx.1
  have hm := (hh.sub (hd.const_mul m)).eventually
    (gt_mem_nhds (show e x - m*x < -pressure e x m + η by unfold pressure;linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hm.and
    (hd.eventually (lt_mem_nhds (show x - η < x by linarith))))
  filter_upwards [eventually_ge_atTop (side N)] with L hL
  rintro ⟨hl,k,hk⟩
  obtain ⟨n,hNn,rfl⟩ : ∃ n ≥ N, L = side n := by
    unfold side at *
    exact ⟨k-2,by omega,by omega⟩
  have hv : (0:ℝ) < torusSites d (side n) := by
    have : 0 < side n := by omega
    unfold torusSites; positivity
  exact ⟨rounded d x n,rounded_le d hx n,
    (div_le_iff₀ hv).mpr (Nat.floor_le (mul_nonneg hx.1 hv.le)),
    (hN n hNn).2.le,(hN n hNn).1.le⟩

end FixedU
