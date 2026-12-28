-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.GramSign
public import FixedU.CubeStrip
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open scoped InnerProductSpace ComplexConjugate

namespace Marginal

variable {d : Dim} {L n n' : ℕ} [NeZero L] {I S : Region d L} {A : Op d L}
  {g : TJConf (V d L) → ℝ}

lemma off_sector (hb : BlockLocal S A) (h : Occupation d L → ℝ) (x y : TJConf ↥I)
    (r : TJConf ↥Iᶜ) (he : (holes x).card ≠ (holes y).card) :
    entry I h A x y r r = 0 := by
  let k := rawKey (d := d) S
  let X := occ I x r
  let Y := occ I y r
  have hne : k X ≠ k Y := by
    intro hk
    have hc := congrArg (fun a : Key d L => a.2.val) hk
    unfold k X Y occ at hc
    rw [keys_equal _ _ (noDouble_emb _),keys_equal _ _ (noDouble_emb _)] at hc
    change (vacant (d := d) (emb (cfg I x r))).card =
      (vacant (d := d) (emb (cfg I y r))).card at hc
    rw [vac_emb (d := d),vac_emb (d := d),cfg,cfg,Tensor.holes_joinT,Tensor.holes_joinT,
      Tensor.card_joinS,Tensor.card_joinS] at hc
    exact he (Nat.add_right_cancel hc)
  have hY : Blocks.part k (k Y) (fockKet Y) = fockKet Y := by
    ext B
    by_cases hy : B = Y <;> simp [Blocks.part_apply,fockKet_apply,hy]
  have hm : A (Blocks.part k (k Y) (fockKet Y)) = Blocks.part k (k Y) (A (fockKet Y)) :=
    hb _ _
  rw [hY] at hm
  have hx := congrArg (fun z : Vec d L => z X) hm
  change A (fockKet Y) X = Blocks.part k (k Y) (A (fockKet Y)) X at hx
  rw [Blocks.part_apply,ite_eq_right hne] at hx
  exact mul_eq_zero_of_right _ hx

theorem recipe_equal (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (hS : S ⊆ I)
    (φ : Recorded d L n) (ψ : Recorded d L n')
    (hr : complexReduced I (amplitudes g φ.ψ) = complexReduced I (amplitudes g ψ.ψ))
    (p : Recipe d) :
    (∑ i, expect (localTerm p S) (φ.ψ i)) = ∑ i, expect (localTerm p S) (ψ.ψ i) := by
  obtain ⟨h,w,hh,hw,hf⟩ :=
    choose_gauge (torusGraph d.toNat L) (torus_bipartite d.toNat L ht.2) I
  have hc := torus_reachable (d := d) (L := L) (by have := ht.1; omega)
  have ha := Swap.local_natural (d := d) (orbital_signs I) hh S
    (fun x hx i => Finset.mem_product.mpr ⟨hS hx,Finset.mem_univ _⟩) p
  let r : TJConf ↥Iᶜ := fun _ => none
  rw [trace_formula hh ha φ.ψ φ.projected r,trace_formula hh ha ψ.ψ ψ.projected r]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases he : (holes x).card = (holes y).card
  · have hxy := congrFun (congrFun hr x) y
    rw [gram_entry hc hg hf hw φ.ψ x y he,gram_entry hc hg hf hw ψ.ψ x y he] at hxy
    have hn (a : TJConf ↥I) : phase I w a ≠ 0 := by
      intro hz
      have hs : phase I w a * phase I w a = 1 :=
        prod_mul_self_eq_one _ _ fun z => hw z.val
      simp [hz] at hs
    rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (hn x) (hn y))) hxy]
  · rw [off_sector (BlockLocal.of_recipe (d := d) S p) h x y r he,zero_mul,zero_mul]

/-- Any complex reduced state in the vacancy gauge determines the expectation
of every compressed number-conserving local recipe in the original electron basis. -/
theorem preserve_z (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (φ : Recorded d L n) (ψ : Recorded d L n')
    (hr : complexReduced I (amplitudes g φ.ψ) = complexReduced I (amplitudes g ψ.ψ))
    (Z : Perturbation d) (hS : S ⊆ I) :
    (∑ i, expect (Z.term S) (φ.ψ i)) = ∑ i, expect (Z.term S) (ψ.ψ i) := by
  have hφ (p : Recipe d) (i : Fin n) : expect (compress (d := d) (localTerm p S)) (φ.ψ i) =
      expect (localTerm p S) (φ.ψ i) := Spin.proj_expect _ (φ.projected i)
  have hψ (p : Recipe d) (i : Fin n') : expect (compress (d := d) (localTerm p S)) (ψ.ψ i) =
      expect (localTerm p S) (ψ.ψ i) := Spin.proj_expect _ (ψ.projected i)
  simp only [Perturbation.term,Perturbation.first,Perturbation.rest,Spin.expect_add (d := d),
    hφ,hψ,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (recipe_equal ht hg hS φ ψ hr Z.short) (recipe_equal ht hg hS φ ψ hr Z.tail)

theorem preserve_local (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (φ : Recorded d L n) (ψ : Recorded d L n')
    (hr : complexReduced I (amplitudes g φ.ψ) = complexReduced I (amplitudes g ψ.ψ))
    (Z : Perturbation d) :
    (∑ i, Spin.localZ Z I (φ.ψ i)) = ∑ i, Spin.localZ Z I (ψ.ψ i) := by
  unfold Spin.localZ
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S hS => preserve_z ht hg φ ψ hr Z (Finset.mem_powerset.mp hS)

end Marginal

end FixedU
