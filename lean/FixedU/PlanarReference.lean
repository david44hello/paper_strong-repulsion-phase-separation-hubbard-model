-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BareEnergy
public import FixedU.PlanarShift
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L h n : ℕ} [NeZero L] {J m aZ x η : ℝ} {e : ℝ → ℝ}
    {g : TJConf (V d L) → ℝ} {Z : Perturbation d}

lemma canonical_floor (he : HasLimit d (Z.excess J) e)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L →
    ∃ h ≤ torusSites d L, h = ⌊x * (torusSites d L:ℝ)⌋₊ ∧ holeDensity d L h ≤ x ∧ x - η ≤ holeDensity d L h ∧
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
  exact ⟨rounded d x n,rounded_le d hx n,rfl,
    (div_le_iff₀ hv).mpr (Nat.floor_le (mul_nonneg hx.1 hv.le)),
    (hN n hNn).2.le,(hN n hNn).1.le⟩

/-- The finite-volume pressure of Section 4 is taken over the entire
projected space. The near-minimizer can be chosen in a single sector,
with its hole density approaching the point of support from below. -/
theorem reference_floor (hj : 0 < J) (ha : Spin.ExchangeLimit Z J aZ)
    (he : HasLimit d (Z.excess J) e) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hs : Supports e x m) (hη : 0 < η) :
    let R := polaronR d (4/J)
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∃ pL : ℝ, |pL - pressure e x m / J| ≤ η ∧
    ∃ k ≤ torusSites d L, k = ⌊x * (torusSites d L:ℝ)⌋₊ ∧ holeDensity d L k ≤ x ∧ x-η ≤ holeDensity d L k ∧
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
      MinimumAt Z aZ R m pL g ∧
      (∀ n : ℕ, ∀ f : Recorded d L n, (-pL) * vol d R (Finset.univ : Region d L) ≤
        surfaceRecorded Z aZ R m Finset.univ g f) ∧
      ∃ φ ∈ sectorP d L k, ‖φ‖ = 1 ∧
        surfaceZ Z aZ R m Finset.univ g φ ≤ (-pL+η)*vol d R (Finset.univ : Region d L) := by
  intro R
  have ht : 0 < η/2*J := by positivity
  filter_upwards [ha _ (half_pos hη),canonical_lower he hs ht,
    canonical_floor he hx m (lt_min hη ht)] with L hshift hlo hup
  intro inst hL
  obtain ⟨k,hk,hfloor,hk1,hk2,hk3⟩ := hup hL
  obtain ⟨h,hm⟩ := minimizing_level Z J m L
  have h1 := (le_div_iff₀ hj).mpr (show (-pressure e x m / J - η/2)*J ≤
      canonicalCost Z J m L h by
    rw [sub_mul,div_mul_cancel₀ _ hj.ne']
    exact hlo hL _ hm.1)
  have h2 : canonicalCost Z J m L k / J ≤ -pressure e x m / J + η/2 := by
    rw [div_le_iff₀ hj,add_mul,div_mul_cancel₀ _ hj.ne']
    exact hk3.trans (add_le_add le_rfl (min_le_right _ _))
  have h3 := div_le_div_of_nonneg_right (hm.2 k hk) hj.le
  have h4 : |shiftCost Z J aZ L| ≤ η/2 := by
    rw [shiftCost,abs_sub_comm]
    exact hshift hL
  refine ⟨-levelCost Z J m aZ L h,?_,k,hk,hfloor,hk1,?_,?_⟩
  · rw [levelCost,abs_le]
    rw [neg_div] at h1 h2
    constructor <;> linarith only [h1,h2,h3,(abs_le.mp h4).1,(abs_le.mp h4).2]
  · exact (sub_le_sub_left (min_le_left _ _) _).trans hk2
  intro g hg
  refine ⟨minimum_at_level hj hL hg aZ hm,?_,?_⟩
  · intro n f
    rw [neg_neg]
    exact minimum_recorded hj hL hg aZ hm f
  obtain ⟨φ,hφ,hφ1,hφc⟩ := canonical_ground hj hL hg Z aZ m hk
  refine ⟨φ,hφ,hφ1,?_⟩
  rw [hφc,neg_neg,levelCost]
  exact mul_le_mul_of_nonneg_right (by linarith only [h1,h2]) (scaled_positive hj d L).le

lemma planar_sector {g : TJConf (V .d2 L) → ℝ} {ψ : Vec .d2 L}
    (hh : h ≤ torusSites .d2 L) (hp : ψ ∈ sectorP .d2 L h) :
    SquareTJ.PlanarZ.inSector h (LocalGauge.gauged g ψ) := by
  have hcard : Fintype.card (V .d2 L) = torusSites .d2 L := card_site _ _
  exact LocalGauge.suppOn_gauged (g := g) (by rw [hcard]; exact hh) (by rw [hcard]; exact hp.2)

end FixedU
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface GlueAverage

variable {d : Dim} {L h : ℕ} [NeZero L] {J R C₀ ε aZ b m δ ξ : ℝ}
  {Z : Perturbation d} {ψ : Vec d L} {g : TJConf (V d L) → ℝ}

/-- Unperturbed occupation and surface-energy bounds for the reference wave. -/
theorem unshifted_energy (ht : IsEvenTorusSize L) (hh : h ≤ torusSites d L)
    (hp : ψ ∈ sectorP d L h) (hn : ‖ψ‖ = 1)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hj : 0 < J) (hr : R = polaronR d (4/J))
    (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L) (hc : 0 ≤ C₀)
    (ha : |aZ-exchangeDensity d.toNat| ≤ ε) (hb : 0 ≤ b)
    (hd : holeDensity d L h ≤ cutoff d J (8*b)) :
    let Λ := (Finset.univ : Region d L)
    let V := vol d R Λ
    surfaceZ Z aZ R m Λ g ψ ≤ ξ*V →
    occupation d Λ (LocalGauge.gauged g ψ) ≤ rhoStarConst d * V ∧
    surfaceEnergy d R (R^2*m) Λ (LocalGauge.gauged g ψ) ≤
      (ξ + 2*ε + (shortFactor d C₀ / R^d.toNat)*rhoStarConst d)*V := by
  intro Λ V hs
  have hR : 0 < R := hr.symm ▸ polaronR_pos d (by positivity)
  have hv : 0 < V := volume_pos d L hR
  have hV : V = (torusSites d L:ℝ) * (R^d.toNat)⁻¹ :=
    (vol_univ d L R).trans (div_eq_mul_inv _ _)
  have ho := (fixed_charge_wave ht hh hp hg J).2
  rw [hn,one_pow,mul_one] at ho
  have hcount : (h:ℝ) ≤ rhoStarConst d * V := by
    have he := length_vol d hj
    rw [← hr,Real.rpow_neg hR.le,← dim_cast,Real.rpow_natCast] at he
    change (h:ℝ) / torusSites d L ≤ (1-8*b)*rhoStarConst d * J^densExp d at hd
    rw [← he,div_le_iff₀ (torusSites_pos_real d (L := L)),
      mul_assoc _ ((R^d.toNat)⁻¹),mul_comm ((R^d.toNat)⁻¹),← hV] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Sec1.rhoStarConst_pos d).le (by linarith only [hb])) hv.le)
  refine ⟨ho.trans_le hcount,?_⟩
  have hJ : R^2 * J = (R^d.toNat)⁻¹ :=
    hr.symm ▸ Absorb.polaronR_sq_mul_exchange d hj
  have hz : -(shortFactor d C₀ / R^d.toNat * h + ε*V) ≤
      R^2 * expect (Z.total L) ψ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (abs_le.mp (total_perturbation hA hj hc hL ht hh hp hn)).1 (sq_nonneg R))
    rw [div_eq_mul_inv,hV,← hJ]
    ring
  have hcost := mul_le_mul_of_nonneg_left hcount
    (show 0 ≤ shortFactor d C₀ / R^d.toNat by unfold shortFactor; positivity)
  have hbase := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hv.le
  simp only [Λ,V,surfaceZ,all_term,hn,one_pow,mul_one,surfaceEnergy,ho] at hs hz hcost hbase ⊢
  linarith only [hs,hz,hcost,hbase]

end FixedU
