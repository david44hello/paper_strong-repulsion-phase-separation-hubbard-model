-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.GrandUnits
public import FixedU.RemovalLocal
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L h q : ℕ} [NeZero L] {J m p ξ c η aZ : ℝ}
    {Z : Perturbation d} {ψ : Vec d L} {r : Reading d L q}

/-- Normalized leaf estimate for the regional energies. The penalty
coefficient c is expressed in unscaled units. -/
def ScaledFloor (Z : Perturbation d) (J m p c ξ aZ : ℝ) (r : Reading d L q) : Prop :=
  let R := polaronR d (4/J)
  ∀ i : Fin r.count, ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorP d L h,
    ‖ψ‖ = 1 → (∀ X, r.amplitudes i (vacant (d := d) X) = 0 → ψ X = 0) →
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
      -(R^2*p) * ((torusSites d L:ℝ) - Grid.nonfull d L q (r.labels i)) +
        R^2*(2*c)*r.pay J i ψ - ξ * vol d R (Finset.univ : Region d L) ≤
        localGrandZ Z aZ R m Finset.univ g ψ

lemma pay_smul (r : Reading d L q) (i : Fin r.count) (J t : ℝ) (ψ : Vec d L) :
    r.pay J i ((t:ℂ) • ψ) = t^2 * r.pay J i ψ := by
  unfold Reading.pay
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [PiLp.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]

lemma grandZ_smul (Z : Perturbation d) (J m t : ℝ) (h : ℕ) (ψ : Vec d L) :
    grandZ Z J m h ((t:ℂ) • ψ) = t^2 * grandZ Z J m h ψ := by
  unfold grandZ
  have he := expect_smul_real (Z.ham J L) t ψ
  unfold expect at he
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma floor_of_unit (hu : ∀ i : Fin r.count, ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorP d L h,
    ‖ψ‖ = 1 → (∀ X, r.amplitudes i (vacant (d := d) X) = 0 → ψ X = 0) →
    -p * (torusSites d L - Grid.nonfull d L q (r.labels i)) - η * torusSites d L +
      2*c*r.pay J i ψ ≤ grandZ Z J m h ψ) : FloorAt Z J m p c η r := by
  intro i k hk φ hφ hf
  by_cases h0 : φ = 0
  · simp [h0,Reading.pay,grandZ]
  have hn := norm_pos_iff.mpr h0
  let t := ‖φ‖⁻¹
  have ht : ‖(t:ℂ) • φ‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold t; positivity)]
    exact inv_mul_cancel₀ hn.ne'
  have h := hu i k hk _ (Submodule.smul_mem _ _ hφ) ht (fun X hx => by simp [hf X hx])
  rw [grandZ_smul,pay_smul] at h
  unfold t at h
  rw [inv_pow] at h
  field_simp at h
  linarith only [h]

theorem scaled_to_finite (hj : 0 < J) (ha : Spin.ExchangeLimit Z J aZ)
    (m p c : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ r : Reading d L q, ScaledFloor Z J m p c (η/(2*J)) aZ r → FloorAt Z J m p c η r := by
  let R := polaronR d (4/J)
  have hr : 0 < R := polaronR_pos d (by positivity)
  have hrj : R^2 * J = (R^d.toNat)⁻¹ := Absorb.polaronR_sq_mul_exchange d hj
  filter_upwards [grand_uniform hj ha m (show 0 < η/(2*J) by positivity)] with L h
  intro inst hL r hf
  obtain ⟨g,hg⟩ := exists_localGauge (torusGraph d.toNat L) (torus_bipartite d.toNat L hL.2)
  apply floor_of_unit
  intro i k hk ψ hp h1 hψ
  have he := hf i k hk ψ hp h1 hψ g hg
  have hv := (abs_le.mp (h hL g hg k hk ψ hp)).2
  rw [h1,one_pow,mul_one] at hv
  have hvol : η/(2*J) * vol d R (Finset.univ : Region d L) =
      η/2 * R^2 * torusSites d L := by
    rw [vol,Finset.card_univ,card_site,div_eq_mul_inv _ (R^d.toNat),← hrj,torusSites]
    field_simp
  rw [hvol] at he hv
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [he,hv]

end FixedU
