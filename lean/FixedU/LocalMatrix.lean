-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.OrderedGauge
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma splice_ket (P : Finset ι) (h : Finset ι → ℝ) (U V : Finset ι) :
    Swap.splice P h (fockKet U) (fockKet V) (Swap.patch P V U) =
      ((h (Swap.patch P U V) : ℂ) * h U * h V) • fockKet (Swap.patch P U V) := by
  ext X
  simp only [Swap.splice,WithLp.ofLp_toLp,fockKet_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases he : X = Swap.patch P U V
  · subst X
    simp [Swap.patch_self]
  rw [ite_eq_right he,mul_zero]
  by_cases h1 : Swap.patch P X (Swap.patch P V U) = U
  · have h2 : Swap.patch P (Swap.patch P V U) X ≠ V := by
      intro hv
      apply he
      have heq := Swap.patch_self P X (Swap.patch P V U)
      rw [h1,hv] at heq
      exact heq.symm
    simp [h2]
  simp [h1]

lemma sign_sq {h : Finset ι → ℝ} {s : SignRule ι} (hh : Swap.Gauge s h) (X : Finset ι) :
    (h X : ℂ) * h X = 1 := by rw [← Complex.ofReal_mul,hh.1,Complex.ofReal_one]

end

variable {W : Type} [Fintype W] [DecidableEq W] {I : Finset W}
  {h : Conf W → ℝ} {s : SignRule (W × Fin 2)}
  {A : Module.End ℂ (Fock (W × Fin 2))}

def cfg (I : Finset W) (x : TJConf ↥I) (z : TJConf ↥Iᶜ) :=
  Tensor.joinT (regionEquiv I) x z

def occ (I : Finset W) (x : TJConf ↥I) (z : TJConf ↥Iᶜ) := emb (cfg I x z)

lemma occ_inj {x y : TJConf ↥I} {z v : TJConf ↥Iᶜ} :
    occ I x z = occ I y v ↔ x = y ∧ z = v := by
  rw [occ,occ,emb_injective.eq_iff,cfg,cfg,Tensor.joinT_inj]

lemma occ_patch (x y : TJConf ↥I) (z v : TJConf ↥Iᶜ) :
    Swap.patch (I ×ˢ (Finset.univ : Finset (Fin 2))) (occ I x z) (occ I y v) = occ I x v := by
  ext ⟨a,i⟩
  rw [Swap.patch_mem]
  have hx (b : ↥I) (p : TJConf ↥I) (r : TJConf ↥Iᶜ) :
      cfg I p r b.val = p b := Tensor.joinT_inl (regionEquiv I) p r b
  have hz (b : ↥Iᶜ) (p : TJConf ↥I) (r : TJConf ↥Iᶜ) :
      cfg I p r b.val = r b := Tensor.joinT_inr (regionEquiv I) p r b
  by_cases ha : a ∈ I
  · simp only [Finset.mem_product,ha,Finset.mem_univ,and_self,ite_true,occ,mem_emb,hx ⟨a,ha⟩]
  · simp only [Finset.mem_product,ha,false_and,ite_false,occ,mem_emb,hz ⟨a,Finset.mem_compl.mpr ha⟩]

def entry (I : Finset W) (h : Conf W → ℝ) (A : Module.End ℂ (Fock (W × Fin 2)))
    (x y : TJConf ↥I) (z v : TJConf ↥Iᶜ) :=
  (h (occ I x z) : ℂ) * h (occ I y v) *
    A (fockKet (occ I y v)) (occ I x z)

/-- A local operator has identical matrices on all exterior configurations
and no matrix elements between two different exterior configurations. -/
theorem local_entry (hh : Swap.Gauge s h)
    (ha : Swap.Natural (I ×ˢ (Finset.univ : Finset (Fin 2))) h A)
    (x y : TJConf ↥I) (z v r : TJConf ↥Iᶜ) :
    entry I h A x y z v = if z = v then entry I h A x y r r else 0 := by
  let P := I ×ˢ (Finset.univ : Finset (Fin 2))
  let X := occ I x z
  let U := occ I y r
  let V := occ I x v
  have he := ha (fockKet U) (fockKet V) (Swap.patch P V U)
  rw [splice_ket,map_smul] at he
  have hm := congrArg (fun f : Fock (W × Fin 2) => f X) he
  dsimp only [X,U,V,P,PiLp.smul_apply,smul_eq_mul,Swap.splice,WithLp.ofLp_toLp] at hm
  simp only [occ_patch,fockKet_apply,occ_inj,true_and] at hm
  have hp (T : Conf W) : (h T : ℂ) ≠ 0 :=
    fun h0 => by have := sign_sq hh T; simp [h0] at this
  by_cases hz : z = v
  · subst v
    rw [ite_eq_left rfl] at hm ⊢
    unfold entry
    apply mul_left_cancel₀ (mul_ne_zero (hp (occ I y r)) (hp (occ I x z)))
    have hk := sign_sq hh (occ I x z)
    have hj := sign_sq hh (occ I y r)
    linear_combination (h (occ I x z) : ℂ) * hm +
      (h (occ I x z) * h (occ I x r) * A (fockKet (occ I y r)) (occ I x r)) * hk -
      (h (occ I x z) * h (occ I x r) * A (fockKet (occ I y r)) (occ I x r)) * hj
  · rw [ite_eq_right hz] at hm ⊢
    rw [mul_zero,mul_zero] at hm
    have h0 := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (mul_ne_zero (hp _) (hp _)) (hp _))
    rw [entry,h0,mul_zero]

end Marginal

end FixedU
