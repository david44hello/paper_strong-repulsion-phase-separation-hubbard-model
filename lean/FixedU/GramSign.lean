-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LocalTrace
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal
variable {W : Type} [Fintype W] [DecidableEq W] {I : Finset W}
  {h : Conf W → ℝ} {G : SimpleGraph W} {w : W → ℝ} {g : TJConf W → ℝ}

def phase (I : Finset W) (w : W → ℝ) (x : TJConf ↥I) : ℝ :=
  ∏ a ∈ holes x, w a.val

def amplitudes (g : TJConf W → ℝ) {n : ℕ} (ψ : Fin n → Fock (W × Fin 2))
    (η : TJConf W) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => LocalGauge.gauged g (ψ i) η

lemma coupled (hc : ∀ x y, G.Reachable x y) (hg : IsLocalGauge G g)
    (hf : IsLocalGauge G (assembledGauge I h w)) (hw : ∀ a, w a * w a = 1)
    (x y : TJConf ↥I) (z : TJConf ↥Iᶜ) (he : (holes x).card = (holes y).card) :
    regionGauge I (cfg I x z) * regionGauge I (cfg I y z) *
      (g (cfg I x z) * g (cfg I y z)) =
      phase I w x * phase I w y * (h (occ I x z) * h (occ I y z)) := by
  have ha := equal_count hc hg hf (cfg I y z) (cfg I x z)
    (by rw [cfg,cfg,Tensor.holes_joinT,Tensor.holes_joinT,Tensor.card_joinS,Tensor.card_joinS,he])
  have hb : g (cfg I x z) * g (cfg I y z) =
      assembledGauge I h w (cfg I x z) * assembledGauge I h w (cfg I y z) := by
    exact ratio_agree (hf.sq_one _) (hg.sq_one _) ha
  let out : ℝ := ∏ a ∈ holes z, w a.val
  have ho : out * out = 1 := prod_mul_self_eq_one _ _ fun i => hw i.val
  have hi (v : TJConf ↥I) :
      assembledGauge I h w (cfg I v z) =
      regionGauge I (cfg I v z) * (h (occ I v z) * (phase I w v * out)) := by
    rw [assembledGauge,cfg,Tensor.holes_joinT,Tensor.prod_joinS]
    rfl
  rw [hb,hi,hi]
  calc
    _ = (regionGauge I (cfg I x z) * regionGauge I (cfg I x z)) *
        (regionGauge I (cfg I y z) * regionGauge I (cfg I y z)) *
        (out*out) * (phase I w x * phase I w y * (h (occ I x z) * h (occ I y z))) := by ring
    _ = _ := by rw [regionGauge_sq,regionGauge_sq,ho,one_mul,one_mul,one_mul]

lemma gram_entry (hc : ∀ x y, G.Reachable x y) (hg : IsLocalGauge G g)
    (hf : IsLocalGauge G (assembledGauge I h w)) (hw : ∀ a, w a * w a = 1)
    {n : ℕ} (ψ : Fin n → Fock (W × Fin 2))
    (x y : TJConf ↥I) (he : (holes x).card = (holes y).card) :
    complexReduced I (amplitudes g ψ) x y =
      (phase I w x * phase I w y : ℝ) * reduced I h ψ x y := by
  unfold complexReduced reduced
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [PiLp.inner_apply,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he' := congrArg Complex.ofReal (coupled hc hg hf hw x y z he)
  push_cast at he'
  simp only [amplitudes,LocalGauge.gauged,WithLp.ofLp_toLp,component,
    RCLike.inner_apply,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  unfold occ cfg at *
  linear_combination (conj (ψ i (emb (Tensor.joinT (regionEquiv I) x z))) *
    ψ i (emb (Tensor.joinT (regionEquiv I) y z))) * he'

end Marginal

end FixedU
