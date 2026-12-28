-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PressureWindow
public import FixedU.Dephase
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
open scoped InnerProductSpace
variable {d : Dim} {L h : ℕ} [NeZero L] {J m R aZ : ℝ}
    {g : TJConf (V d L) → ℝ} {ψ : Vec d L} {Z : Perturbation d}

lemma surface_local (ht : IsEvenTorusSize L) (Z : Perturbation d) (aZ R m : ℝ)
    (I : Region d L) (g : TJConf (V d L) → ℝ) (ψ : Vec d L) :
    surfaceZ Z aZ R m I g ψ = localGrandZ Z aZ R m I g ψ -
      exchangeDensity d.toNat / (2*d.toReal) * (boundary d L I).card *
        nsq (LocalGauge.gauged g ψ) / R^d.toNat := by
  rw [surfaceZ,surface_local_eq d ht.1,localGrandZ]
  ring

lemma surface_torus (ht : IsEvenTorusSize L) (Z : Perturbation d) (aZ R m : ℝ)
    (g : TJConf (V d L) → ℝ) (ψ : Vec d L) :
    surfaceZ Z aZ R m Finset.univ g ψ = localGrandZ Z aZ R m Finset.univ g ψ := by
  rw [surface_local ht]
  simp [boundary]

def shiftCost (Z : Perturbation d) (J aZ : ℝ) (L : ℕ) [NeZero L] :=
  aZ - (-Z.F J L 0 / torusSites d L)/J

lemma scaled_volume (hj : 0 < J) (d : Dim) (L : ℕ) [NeZero L] :
    let R := polaronR d (4/J)
    vol d R (Finset.univ : Region d L) = R^2 * J * (torusSites d L:ℝ) := by
  intro R
  rw [vol,Finset.card_univ,card_site,div_eq_mul_inv,torusSites,
    Absorb.polaronR_sq_mul_exchange d hj,mul_comm]

lemma scaled_positive (hj : 0 < J) (d : Dim) (L : ℕ) [NeZero L] :
    0 < vol d (polaronR d (4/J)) (Finset.univ : Region d L) := by
  have := polaronR_pos d (show 0 < 4/J by positivity)
  have := torusSites_pos_real d (L := L)
  rw [scaled_volume hj]
  positivity

lemma canonical_le_grand (Z : Perturbation d) (J m : ℝ) (hp : ψ ∈ sectorP d L h) :
    canonicalCost Z J m L h * (torusSites d L:ℝ) * ‖ψ‖^2 ≤ grandZ Z J m h ψ := by
  have hN := torusSites_pos_real d (L := L)
  have hb : Z.F J L h * ‖ψ‖^2 ≤ expect (Z.ham J L) ψ := lower_homogeneous _ hp
  rw [canonicalCost,Perturbation.excess,dite_eq_right (NeZero.ne L),holeDensity,
    ← mul_div_assoc,← sub_div,div_mul_cancel₀ _ hN.ne',HubbardCoexistence.excessY,grandZ]
  unfold expect at hb
  linarith only [hb]

lemma scaled_cost (hj : 0 < J) (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hh : h ≤ torusSites d L) (hp : ψ ∈ sectorP d L h) (Z : Perturbation d)
    (m aZ : ℝ) :
    let R := polaronR d (4/J)
    let v := vol d R (Finset.univ : Region d L)
    localGrandZ Z aZ R m Finset.univ g ψ =
      (grandZ Z J m h ψ / torusSites d L / J) * v + shiftCost Z J aZ L * v * ‖ψ‖^2 := by
  intro R v
  have hN := torusSites_pos_real d (L := L)
  have he : grandZ Z J m h ψ / torusSites d L / J * v = R^2 * grandZ Z J m h ψ := by
    unfold v
    rw [scaled_volume hj]
    field_simp
    rfl
  rw [he,shiftCost]
  linarith only [grand_difference (aZ := aZ) (m := m) (Z := Z) hj ht hh hp hg]

lemma canonical_ground (hj : 0 < J) (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (Z : Perturbation d)
    (aZ m : ℝ) (hh : h ≤ torusSites d L) :
    let R := polaronR d (4/J)
    ∃ φ ∈ sectorP d L h, ‖φ‖ = 1 ∧
      surfaceZ Z aZ R m Finset.univ g φ =
        (canonicalCost Z J m L h / J + shiftCost Z J aZ L) *
          vol d R (Finset.univ : Region d L) := by
  intro R
  obtain ⟨φ,hp,h1,hc⟩ := grand_ground Z J m L h
  refine ⟨φ,hp,h1,?_⟩
  rw [surface_torus ht,scaled_cost hj ht hg hh hp,h1,one_pow,mul_one,hc,add_mul]
  rfl

end FixedU
