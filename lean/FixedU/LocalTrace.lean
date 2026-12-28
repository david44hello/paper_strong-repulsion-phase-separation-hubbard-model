-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LocalMatrix
public import FixedU.SectorRatio
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal
variable {W : Type} [Fintype W] [DecidableEq W] {I : Finset W}
  {h : Conf W → ℝ} {s : SignRule (W × Fin 2)}
  {A : Module.End ℂ (Fock (W × Fin 2))}

lemma projected_decomp {ψ : Fock (W × Fin 2)} (hp : ψ ∈ projectedSpace W) :
    ψ = ∑ η : TJConf W, ψ (emb η) • fockKet (emb η) := by
  refine (fock_decomp ψ).trans ?_
  symm
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) fun η => ?_
  have hz : ψ X = 0 := hp X fun hd => hx (exists_emb_of_noDouble hd)
  rw [hz,zero_smul]
  rfl

lemma eval_projected {ψ : Fock (W × Fin 2)} (hp : ψ ∈ projectedSpace W)
    (A : Module.End ℂ (Fock (W × Fin 2))) (X : Conf W) :
    A ψ X = ∑ η : TJConf W, ψ (emb η) * A (fockKet (emb η)) X := by
  conv => lhs; rw [projected_decomp hp,map_sum]
  simp only [map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]

lemma eval_split {ψ : Fock (W × Fin 2)} (hp : ψ ∈ projectedSpace W)
    (A : Module.End ℂ (Fock (W × Fin 2))) (X : Conf W) (I : Finset W) :
    A ψ X = ∑ y : TJConf ↥I, ∑ v : TJConf ↥Iᶜ, ψ (occ I y v) * A (fockKet (occ I y v)) X := by
  rw [eval_projected hp,← Fintype.sum_prod_type']
  let e : TJConf ↥I × TJConf ↥Iᶜ ≃ TJConf W :=
    Equiv.ofBijective (fun p => cfg I p.1 p.2)
      ⟨fun p q h => Prod.ext ((Tensor.joinT_inj (regionEquiv I)).mp h).1
        ((Tensor.joinT_inj (regionEquiv I)).mp h).2,
       fun η => by
         obtain ⟨x,z,h⟩ := Tensor.exists_joinT (regionEquiv I) η
         exact ⟨(x,z),h⟩⟩
  exact (Equiv.sum_comp e (fun η => ψ (emb η) * A (fockKet (emb η)) X)).symm

def component (I : Finset W) (h : Conf W → ℝ) (ψ : Fock (W × Fin 2)) (x : TJConf ↥I)
    (z : TJConf ↥Iᶜ) := (h (occ I x z) : ℂ) * ψ (occ I x z)

lemma apply_component (hh : Swap.Gauge s h)
    (ha : Swap.Natural (I ×ˢ (Finset.univ : Finset (Fin 2))) h A)
    {ψ : Fock (W × Fin 2)} (hp : ψ ∈ projectedSpace W)
    (x : TJConf ↥I) (z r : TJConf ↥Iᶜ) :
    component I h (A ψ) x z = ∑ y : TJConf ↥I, entry I h A x y r r * component I h ψ y z := by
  unfold component
  rw [eval_split hp A _ I, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  let H := fun v => entry I h A x y z v * ((h (occ I y v) : ℂ) * ψ (occ I y v))
  refine Eq.trans (b := ∑ v, H v) (Finset.sum_congr rfl fun v _ => ?_) ?_
  · unfold H entry
    linear_combination -(h (occ I x z) * ψ (occ I y v) * A (fockKet (occ I y v)) (occ I x z)) *
      sign_sq hh (occ I y v)
  · simp only [H,local_entry hh ha x y z _ r,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]

def reduced (I : Finset W) (h : Conf W → ℝ) {n : ℕ} (ψ : Fin n → Fock (W × Fin 2))
    (x y : TJConf ↥I) : ℂ :=
  ∑ z, ∑ i, conj (component I h (ψ i) x z) * component I h (ψ i) y z

theorem trace_formula (hh : Swap.Gauge s h)
    (ha : Swap.Natural (I ×ˢ (Finset.univ : Finset (Fin 2))) h A)
    {n : ℕ} (ψ : Fin n → Fock (W × Fin 2)) (hp : ∀ i, ψ i ∈ projectedSpace W)
    (r : TJConf ↥Iᶜ) :
    (∑ i, expect A (ψ i)) =
      ∑ x, ∑ y, (entry I h A x y r r * reduced I h ψ x y).re := by
  have hrow (i : Fin n) :
      expect A (ψ i) = ∑ x : TJConf ↥I, ∑ z : TJConf ↥Iᶜ, ∑ y : TJConf ↥I,
        (entry I h A x y r r * (conj (component I h (ψ i) x z) * component I h (ψ i) y z)).re := by
    rw [expect,PiLp.inner_apply,Complex.re_sum]
    have he : (∑ X, (⟪ψ i X, A (ψ i) X⟫_ℂ).re) =
        ∑ η : TJConf W, (⟪ψ i (emb η), A (ψ i) (emb η)⟫_ℂ).re := by
      symm
      refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) fun η => ?_
      have hz : ψ i X = 0 := hp i X fun hd => hx (exists_emb_of_noDouble hd)
      rw [hz,inner_zero_left,Complex.zero_re]
      rfl
    rw [he,Pinned.sum_joinT (regionEquiv I)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    have he' : ⟪ψ i (occ I x z), A (ψ i) (occ I x z)⟫_ℂ =
        conj (component I h (ψ i) x z) * component I h (A (ψ i)) x z := by
      rw [RCLike.inner_apply,component,component,map_mul,Complex.conj_ofReal]
      linear_combination -(conj (ψ i (occ I x z)) * A (ψ i) (occ I x z)) * sign_sq hh (occ I x z)
    change (⟪ψ i (occ I x z), A (ψ i) (occ I x z)⟫_ℂ).re = _
    rw [he',apply_component hh ha (hp i) x z r,Finset.mul_sum,Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => congrArg Complex.re (by ring)
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [reduced,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_comm

end Marginal

end FixedU
