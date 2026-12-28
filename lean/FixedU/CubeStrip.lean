-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ExteriorBound
public import FixedU.BRecPoly
public import FixedU.Reach
public import WeakExchange.DyadicPathsCubes
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L q r : ℕ} [NeZero L]

omit [NeZero L] in
lemma torus_step_reachable (hL : 1 < L) (x : V d L) (j : Fin d.toNat) (n : ℕ) :
    (torusGraph d.toNat L).Reachable x (x + Pi.single j (n : ZMod L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Pi.single_add,← add_assoc]
    exact ih.trans (BeforeCut.torusBond_adj hL j _).reachable

lemma torus_reachable (hL : 1 < L) (x y : V d L) : (torusGraph d.toNat L).Reachable x y := by
  have hs (F : Finset (Fin d.toNat)) :
      (torusGraph d.toNat L).Reachable x (x + ∑ j ∈ F, Pi.single j (y j - x j)) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi,add_comm (Pi.single i _),← add_assoc]
      have ha := torus_step_reachable (d := d) hL
        (x + ∑ j ∈ F, Pi.single j (y j - x j)) i (y i - x i).val
      rw [ZMod.natCast_zmod_val] at ha
      exact ih.trans ha
  have he : x + ∑ j, Pi.single j (y j - x j) = y := by
    funext i
    rw [Pi.add_apply,Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact Pi.single_eq_of_ne hj.symm _
    · simp
  exact he ▸ hs Finset.univ

lemma maxdist_of_graph (hL : 1 < L) {x y : V d L}
    (h : (torusGraph d.toNat L).dist x y ≤ r) : torusMaxDist x y ≤ r := by
  obtain ⟨p,hp⟩ := (torus_reachable (d := d) hL x y).exists_walk_length_eq_dist
  exact (Budget.near_walk (d := d) p).trans (hp.trans_le h)

def back (r : ℕ) (z : V d L) : V d L := fun i => z i - (r : ZMod L)

lemma in_larger_cube {x y z : V d L} (hy : y ∈ cube q z) (h : torusMaxDist x y ≤ r) :
    x ∈ cube (q+2*r) (back (d := d) r z) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
  have hd : min (x i - y i).val (L-(x i - y i).val) ≤ r*1 := by
    rw [mul_one]
    exact (Finset.le_sup (f := fun i => min (x i - y i).val
      (L-(x i - y i).val)) (Finset.mem_univ i)).trans h
  obtain ⟨k,hk1,hk2,hk⟩ := signed_offset (q := 1) (x i - y i) (by decide) (one_dvd _) (one_dvd _) hd
  rw [Nat.cast_one,one_mul] at hk
  have ht := (Finset.mem_filter.mp hy).2 i
  have ha : ((k+(r:ℤ)).toNat : ZMod L) = (k : ZMod L) + (r : ZMod L) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    rfl
  have he : x i - back (d := d) r z i =
      (((y i-z i).val + (k+(r:ℤ)).toNat : ℕ) : ZMod L) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ha,← hk]
    unfold back
    ring
  rw [he,ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt (by omega)

lemma layer_polynomial (d : Dim) (hrq : r ≤ q) :
    (q+2*r)^d.toNat - q^d.toNat ≤ 2*d.toNat*r*(3*q)^(d.toNat-1) := by
  apply Nat.sub_le_iff_le_add.mpr
  cases d <;> norm_num [Dim.toNat]
  · nlinarith
  · nlinarith [Nat.mul_le_mul_left (r*q) hrq,
      Nat.mul_le_mul_left (r*r) hrq]

theorem cube_outer_layer (hq : 0 < q) (_hr : 0 < r) (hrq : r ≤ q) (hL : 4*q ≤ L) (z : V d L) :
    (Spin.edgeStrip (d := d) r (cube q z)ᶜ).card ≤
      2 * d.toNat * r * (3*q)^(d.toNat - 1) := by
  let B := cube (q+2*r) (back (d := d) r z)
  have hsub : cube q z ⊆ B := fun x hx => in_larger_cube (d := d) hx (by simp)
  have hb : Spin.edgeStrip (d := d) r (cube q z)ᶜ ⊆ B \ cube q z := by
    intro x hx
    obtain ⟨hn,y,hy,hd⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨in_larger_cube (d := d) (y := y) (by simpa using hy)
      (maxdist_of_graph (d := d) (by omega) hd),Finset.mem_compl.mp hn⟩
  apply (Finset.card_le_card hb).trans
  rw [Finset.card_sdiff_of_subset hsub,Paths.card_cube_eq (by omega : q ≤ L)]
  unfold B
  rw [Paths.card_cube_eq (by omega : q+2*r ≤ L)]
  exact layer_polynomial d hrq

end FixedU
