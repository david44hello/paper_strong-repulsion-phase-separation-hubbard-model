-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LayerPrice
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

variable {d : Dim} {L n : ℕ} [NeZero L] {κ : Type} [Fintype κ]
  {g : TJConf (V d L) → ℝ}

section
variable {W : Type} [Fintype W] [DecidableEq W]

def fromWave (g : TJConf W → ℝ) (f : TJConf W → ℂ) : Fock (W × Fin 2) :=
  WithLp.toLp 2 fun X => if h : NoDouble X then
    let η := (exists_emb_of_noDouble h).choose
    (g η : ℂ) * f η
  else 0

lemma from_projected (g : TJConf W → ℝ) (f : TJConf W → ℂ) :
    fromWave g f ∈ projectedSpace W := by
  intro X h
  simp [fromWave,h]

lemma amplitudes_back {g : TJConf W → ℝ} (hg : ∀ η, g η * g η = 1) (f : TJConf W → ℂ) :
    LocalGauge.gauged g (fromWave g f) = f := by
  funext η
  have he := emb_injective (exists_emb_of_noDouble (noDouble_emb η)).choose_spec
  simp only [LocalGauge.gauged,fromWave,WithLp.ofLp_toLp,dite_eq_left (noDouble_emb η),he]
  rw [← mul_assoc,← Complex.ofReal_mul,hg,Complex.ofReal_one,one_mul]

def reindex (F : TJConf W → EuclideanSpace ℂ κ) (i : Fin (Fintype.card κ)) (η : TJConf W) :=
  F η ((Fintype.equivFin κ).symm i)

omit [Fintype W] [DecidableEq W] in
lemma reindex_norm (F : TJConf W → EuclideanSpace ℂ κ) (η : TJConf W) :
    (∑ i, ‖reindex F i η‖^2) = ‖F η‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Equiv.sum_comp (Fintype.equivFin κ).symm (fun i => ‖F η i‖^2)

lemma reindex_nsq (F : TJConf W → EuclideanSpace ℂ κ) :
    (∑ i, nsq (reindex F i)) = nsq F := by
  unfold nsq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => reindex_norm F η

end

def recordWave (hg : ∀ η, g η * g η = 1)
    (F : TJConf (V d L) → EuclideanSpace ℂ κ) (hF : nsq F = 1) :
    Recorded d L (Fintype.card κ) where
  ψ i := fromWave g (reindex F i)
  projected i := from_projected _ _
  unit := by
    simp_rw [← LocalGauge.nsq_gauged hg (from_projected _ _),amplitudes_back hg]
    exact (reindex_nsq F).trans hF

lemma record_gram (hg : ∀ η, g η * g η = 1)
    (F : TJConf (V d L) → EuclideanSpace ℂ κ) (hF : nsq F = 1) (I : Region d L) :
    complexReduced I (amplitudes g (recordWave hg F hF).ψ) = complexReduced I F := by
  funext x y
  refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [amplitudes,WithLp.ofLp_toLp,recordWave,amplitudes_back hg]
  exact Equiv.sum_comp (Fintype.equivFin κ).symm (fun i => ⟪F (cfg I x z) i,F (cfg I y z) i⟫_ℂ)

lemma kinetic_register (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ) :
    (∑ i, kinetic d I (fun η => F η i)) = kinetic d I F := by
  unfold kinetic
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => (ordCost_euclid _ _ _ F).symm

lemma occupation_register (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ) :
    (∑ i, occupation d I (fun η => F η i)) = occupation d I F := by
  unfold occupation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]

lemma singlets_register (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ) :
    (∑ i, singlets d I (fun η => F η i)) = singlets d I F := by
  unfold singlets
  rw [← Finset.sum_div,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold qf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Finset.mul_sum,PiLp.inner_apply]

lemma surface_register (I : Region d L) (F : TJConf (V d L) → EuclideanSpace ℂ κ) (R m : ℝ) :
    (∑ i, surfaceEnergy d R m I (fun η => F η i)) = surfaceEnergy d R m I F := by
  have he : ∑ i, nsq (fun η => F η i) = nsq F := by
    unfold nsq
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun η _ => (PiLp.norm_sq_eq_of_L2 _ (F η)).symm
  unfold surfaceEnergy
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,he,
    kinetic_register,occupation_register,singlets_register]

lemma recorded_old (g : TJConf (V d L) → ℝ) (φ : Recorded d L n)
    (I : Region d L) (R m : ℝ) :
    oldSurface R m I g φ = surfaceEnergy d R (R^2*m) I (amplitudes g φ.ψ) :=
  surface_register I (amplitudes g φ.ψ) R (R^2*m)

lemma record_old (hg : ∀ η, g η * g η = 1)
    (F : TJConf (V d L) → EuclideanSpace ℂ κ) (hF : nsq F = 1) (I : Region d L) (R m : ℝ) :
    oldSurface R m I g (recordWave hg F hF) = surfaceEnergy d R (R^2*m) I F := by
  simp only [oldSurface,Recorded.waves,recordWave,amplitudes_back hg]
  rw [← surface_register I F]
  exact Equiv.sum_comp (Fintype.equivFin κ).symm
    (fun i => surfaceEnergy d R (R^2*m) I (fun η => F η i))

end Marginal

end FixedU
