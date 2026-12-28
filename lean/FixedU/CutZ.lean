-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.JoinZ
public import FixedU.UndopedZ
public import WeakExchange.OutsideCut
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L]

def touchZ (Z : Perturbation d) (E : SetOfSites d L) (ψ : Vec d L) :=
  ∑ S : SetOfSites d L, if Disjoint S E then 0 else expect (Z.term S) ψ

lemma perturbation_cut (Z : Perturbation d) (I : SetOfSites d L) (ψ : Vec d L) :
    Spin.localZ Z I ψ + touchZ Z Iᶜ ψ = Spin.localZ Z Finset.univ ψ := by
  have he (T : SetOfSites d L) :
      Spin.localZ Z T ψ = ∑ S : SetOfSites d L, if S ⊆ T then expect (Z.term S) ψ else 0 := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun S : SetOfSites d L => S ⊆ T) =
      T.powerset by ext; simp]
    rfl
  rw [he,he,touchZ,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ite_eq_left (Finset.subset_univ S)]
  have h : Disjoint S Iᶜ ↔ S ⊆ I := by
    simp only [Finset.disjoint_left,Finset.mem_compl,not_not]
    rfl
  simp only [h]
  split <;> simp

def localGrandZ (Z : Perturbation d) (aZ R m : ℝ) (I : Region d L)
    (g : TJConf (V d L) → ℝ) (ψ : Vec d L) :=
  localGrand d R (R^2*m) I (LocalGauge.gauged g ψ) +
    R^2 * Spin.localZ Z I ψ + (aZ - exchangeDensity d.toNat) * vol d R I * ‖ψ‖^2

def exteriorGrandZ (Z : Perturbation d) (aZ R m : ℝ) (E : Region d L)
    (g : TJConf (V d L) → ℝ) (ψ : Vec d L) :=
  Outside.exteriorGrand d R (R^2*m) E (LocalGauge.gauged g ψ) +
    R^2 * touchZ Z E ψ + (aZ - exchangeDensity d.toNat) * vol d R E * ‖ψ‖^2

/-- The contour cut costs only the singlets on bonds crossing the
boundary. Every perturbation term occurs exactly once. -/
theorem grand_cutZ (Z : Perturbation d) (aZ R m : ℝ) (hr : 0 < R)
    (I : Region d L) (g : TJConf (V d L) → ℝ) (ψ : Vec d L) :
    localGrandZ Z aZ R m I g ψ + exteriorGrandZ Z aZ R m Iᶜ g ψ -
      (boundary d L I).card * nsq (LocalGauge.gauged g ψ) / R ^ d.toNat ≤
    localGrandZ Z aZ R m Finset.univ g ψ := by
  have hc := Outside.exterior_grand_cut d R (R^2*m) hr I (LocalGauge.gauged g ψ)
  have hvol : vol d R I + vol d R Iᶜ = vol d R (Finset.univ : Region d L) := by
    unfold vol
    rw [← add_div,← Nat.cast_add]
    simp
  unfold localGrandZ exteriorGrandZ
  rw [← hvol,← perturbation_cut Z I ψ]
  linarith only [hc]

end FixedU
