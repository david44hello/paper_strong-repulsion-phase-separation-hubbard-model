-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LocalException
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

variable {d : Dim} {L n : ℕ} [NeZero L] {J C₀ ε : ℝ} {Z : Perturbation d}
    {g : TJConf (V d L) → ℝ} {I U : Region d L} {θ : V d L → ℝ}

lemma amplitudes_unit (hg : ∀ η, g η * g η = 1) (ψ : Recorded d L n) :
    nsq (amplitudes g ψ.ψ) = 1 := by
  have h (i : Fin n) : nsq (fun η => amplitudes g ψ.ψ η i) = ‖ψ.ψ i‖^2 :=
    LocalGauge.nsq_gauged hg (ψ.projected i)
  have hs : nsq (amplitudes g ψ.ψ) = ∑ i, nsq (fun η => amplitudes g ψ.ψ η i) := by
    unfold nsq
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    exact Finset.sum_congr rfl fun η _ => PiLp.norm_sq_eq_of_L2 _ _
  simp only [hs,h,ψ.unit]

lemma removed_unit (hg : ∀ η, g η * g η = 1) (ψ : Recorded d L n) (σ : Fin 2)
    (θ : V d L → ℝ) :
    nsq (removeHolesEuclidean (stdSign _) σ θ (amplitudes g ψ.ψ)) = 1 :=
  (removeHolesEuclidean_observables_eq d 0 0 Finset.univ σ θ (amplitudes g ψ.ψ)).1.trans
    (amplitudes_unit hg ψ)

def afterRemoval (hg : ∀ η, g η * g η = 1) (ψ : Recorded d L n) (σ : Fin 2)
    (θ : V d L → ℝ) :=
  recordWave hg _ (removed_unit hg ψ σ θ)

lemma removal_correction (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (ψ : Recorded d L n) (σ : Fin 2) (hθ : ∀ x ∉ U, θ x = 0) (I : Region d L)
    (aZ : ℝ) :
    let R := polaronR d (4/J)
    |correction Z R aZ I (afterRemoval hg.sq_one ψ σ θ) - correction Z R aZ I ψ| ≤
      2 * (shortFactor d C₀ + ε) * vol d R U := by
  intro R
  have hm := (record_gram hg.sq_one _ (removed_unit hg.sq_one ψ σ θ) Uᶜ).trans
    (removal_marginal _ σ (fun x hx => hθ x (Finset.mem_compl.mp hx)))
  rw [correction,correction,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg R)]
  exact local_exception hA hL ht hj hc hg _ ψ hm I

/-- Lemma 14.1 with the perturbation and its correct bulk normalization.
The extra cost is absorbed by the existing lost-volume term. -/
theorem removal_bound (hA : Z.Admissible J C₀ ε) (hL : 2*Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (ψ : Recorded d L n) (σ : Fin 2)
    (S : Region d L) {q₀ : ℕ} (decomp : BoxDecomposition d L q₀ I)
    (aZ m M : ℝ) :
    let R := polaronR d (4/J)
    R^2*m ≤ M → 64 * (2:ℝ) ^ (manyBodyWhitneyExp d M) ≤ R →
    (1 / 2 : ℝ) ^ (manyBodyWhitneyExp d M) * R ≤ (q₀ : ℝ) →
    surfaceRecorded Z aZ R m I g (afterRemoval hg.sq_one ψ σ (thetaS d R S I)) ≤
      surfaceRecorded Z aZ R m I g ψ +
        ((manyBodyLostConst d M + 2*(shortFactor d C₀ + ε)) * vol d R (lostSites d R S I) +
        manyBodyRemConst d M / R^2 * (unitCubesMeeting d L R S).card) := by
  intro R hm hr hq
  have he := surfaceEnergy_removeHolesEuclidean_chiS_le d (S := S) hm decomp hr hq σ
    (amplitudes g ψ.ψ)
  rw [amplitudes_unit hg.sq_one ψ,mul_one] at he
  have hz := removal_correction hA hL ht hj hc hg ψ σ
    (U := lostSites d R S I) (θ := thetaS d R S I)
    (fun _ => thetaS_eq_zero_of_notMem_lostSites d R S I) I aZ
  rw [surface_eq,surface_eq]
  have hold : oldSurface R m I g (afterRemoval hg.sq_one ψ σ (thetaS d R S I)) ≤
      oldSurface R m I g ψ + (manyBodyLostConst d M * vol d R (lostSites d R S I) +
        manyBodyRemConst d M / R^2 * (unitCubesMeeting d L R S).card) := by
    rw [afterRemoval,record_old,recorded_old]
    exact he
  unfold R at *
  linarith only [hold,(abs_le.mp hz).2]

end Marginal

end FixedU
