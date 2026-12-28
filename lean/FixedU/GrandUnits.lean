-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CutZ
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
open scoped InnerProductSpace
variable {d : Dim} {L h : ℕ} [NeZero L] {J aZ m : ℝ} {Z : Perturbation d}
    {ψ : Vec d L} {g : TJConf (V d L) → ℝ}

lemma all_term (Z : Perturbation d) (ψ : Vec d L) :
    Spin.localZ Z Finset.univ ψ = expect (Z.total L) ψ := by
  rw [Perturbation.total,expect_sum_op,Spin.localZ,
    show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp]

lemma fixed_charge_wave (hL : IsEvenTorusSize L) (hh : h ≤ torusSites d L)
    (hp : ψ ∈ sectorP d L h) (hg : IsLocalGauge (torusGraph d.toNat L) g) (J : ℝ) :
    let f := LocalGauge.gauged g ψ
    expect (tJOp (torusGraph d.toNat L) J) ψ + 2*d.toReal*h*‖ψ‖^2 =
      kinetic d Finset.univ f - J * singlets d Finset.univ f ∧
    occupation d Finset.univ f = h * ‖ψ‖^2 := by
  intro f
  have hcard : Fintype.card (V d L) = torusSites d L := card_site _ _
  have hf : SuppOn (fun η => (holes η).card = h) f :=
    LocalGauge.suppOn_gauged (g := g) (by rw [hcard]; exact hh) (by rw [hcard]; exact hp.2)
  have hn : nsq f = ‖ψ‖^2 := LocalGauge.nsq_gauged hg.sq_one hp.1
  refine ⟨?_,by rw [occupation_univ (d := d) hf,hn]⟩
  have hdeg (η : TJConf (V d L)) :
      (∑ x ∈ holes η, ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ)) *
        ‖f η‖^2 = (2*d.toReal*h) * ‖f η‖^2 := by
    by_cases h0 : (holes η).card = h
    · simp_rw [torus_degree d.toNat L (by have := hL.1; omega)]
      rw [Finset.sum_const,h0,nsmul_eq_mul,← dim_cast]
      push_cast
      ring
    · simp [hf η h0]
  have hk := kinetic_sos (stdSign (V d L)) (torusGraph d.toNat L) f
  simp_rw [hdeg,← Finset.mul_sum] at hk
  rw [show ∑ η, ‖f η‖^2 = ‖ψ‖^2 from hn] at hk
  rw [LocalGauge.expect_tJOp hg.toIsVacancyGauge J hp.1,kinetic_univ,singlets_univ,
    Compare.qf_tjMat,← hk]
  unfold f
  ring

/-- Exact change of units. The only difference from the finite grand
potential is the use of the limiting undoped normalization. -/
theorem grand_difference (hj : 0 < J) (hL : IsEvenTorusSize L) (hh : h ≤ torusSites d L)
    (hp : ψ ∈ sectorP d L h) (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    let R := polaronR d (4/J)
    localGrandZ Z aZ R m Finset.univ g ψ - R^2 * grandZ Z J m h ψ =
      (aZ - (-Z.F J L 0 / torusSites d L)/J) *
        vol d R (Finset.univ : Region d L) * ‖ψ‖^2 := by
  intro R
  obtain ⟨ht,ho⟩ := fixed_charge_wave hL hh hp hg J
  have hJ : R^2 * J = (R^d.toNat)⁻¹ := Absorb.polaronR_sq_mul_exchange d hj
  have hcard : ((Finset.univ : Region d L).card:ℝ) = (torusSites d L:ℝ) := by
    rw [Finset.card_univ,card_site]; rfl
  have hN := torusSites_pos_real d (L := L)
  have hs : expect (Z.ham J L) ψ =
      expect (tJOp (torusGraph d.toNat L) J) ψ + expect (Z.total L) ψ := by
    rw [Perturbation.ham,expect,LinearMap.add_apply,inner_add_right,Complex.add_re]
    rfl
  rw [localGrandZ,localGrand,ho,LocalGauge.nsq_gauged hg.sq_one hp.1,all_term,
    grandZ,← show expect (Z.ham J L) ψ = (⟪ψ,Z.ham J L ψ⟫_ℂ).re from rfl,hs]
  unfold vol
  rw [hcard]
  simp only [div_eq_mul_inv,← hJ]
  have hbase : -(Z.F J L 0) * (torusSites d L:ℝ)⁻¹ * J⁻¹ *
      ((torusSites d L:ℝ)*(R^2*J)) = -(Z.F J L 0)*R^2 := by
    field_simp
  linarith only [congrArg (fun z => R^2*z) ht,congrArg (fun z => z * ‖ψ‖^2) hbase]

theorem grand_uniform (hj : 0 < J) (ha : Spin.ExchangeLimit Z J aZ) (m : ℝ) {η : ℝ}
    (hη : 0 < η) :
    let R := polaronR d (4/J)
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
    ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorP d L h,
      |localGrandZ Z aZ R m Finset.univ g ψ - R^2 * grandZ Z J m h ψ| ≤
        η * vol d R (Finset.univ : Region d L) * ‖ψ‖^2 := by
  intro R
  filter_upwards [ha η hη] with L hL
  intro inst ht g hg k hk φ hφ
  have hv : 0 ≤ vol d R (Finset.univ : Region d L) := by
    have : 0 < R := polaronR_pos d (by positivity)
    unfold vol; positivity
  rw [grand_difference hj ht hk hφ hg,abs_mul,abs_mul,abs_of_nonneg hv,
    abs_of_nonneg (sq_nonneg ‖φ‖),abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hL ht) hv) (sq_nonneg _)

end FixedU
