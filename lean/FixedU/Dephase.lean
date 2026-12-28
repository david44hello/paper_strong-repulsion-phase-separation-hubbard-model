-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RegionFloor
public import WeakExchange.SpinReadCell
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface Blocks
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {ψ : Vec d L}

namespace Blocks

lemma coarsen {ι κ γ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq γ]
    {A : Fiber ι →L[ℂ] Fiber ι} {k : ι → κ} (h : Respects A k)
    (p : κ → γ) : Respects A (p ∘ k) := by
  intro c x
  have e (y : Fiber ι) : part (p ∘ k) c y =
      ∑ i : κ, if p i = c then part k i y else 0 := by
    ext a
    let ev : Fiber ι →ₗ[ℂ] ℂ :=
      { toFun := fun z => z a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change part (p ∘ k) c y a = ev (∑ i : κ, if p i = c then part k i y else 0)
    have heval (z : Fiber ι) : ev z = z a := rfl
    rw [map_sum,Finset.sum_eq_single (k a)]
    · by_cases ha : p (k a) = c <;> simp [part_apply,heval,ha]
    · intro i _ hi
      split <;> simp [part_apply,heval,Ne.symm hi]
    · simp
  rw [e,e,map_sum]
  exact Finset.sum_congr rfl fun i _ => by split <;> [exact h _ _;simp]

end Blocks

abbrev HoleIndex (d : Dim) (L : ℕ) := Fin (torusSites d L + 1)

def holeIndex (X : Occupation d L) : HoleIndex d L :=
  ⟨(vacant (d := d) X).card,Nat.lt_succ_of_le
    (by rw [torusSites,← card_site]; exact Finset.card_le_univ _)⟩

def dephase (ψ : Vec d L) (i : HoleIndex d L) : Vec d L :=
  part (holeIndex (d := d)) i ψ

lemma dephase_sector (hp : ψ ∈ projectedSpace (V d L)) (i : HoleIndex d L) :
    dephase ψ i ∈ sectorP d L i := by
  constructor
  · intro X hx
    simp [dephase,part_apply,hp X hx]
  · intro X hx
    by_cases hn : NoDouble X
    · have hc := card_add_vacant_eq (d := d) X
      rw [show doublons (d := d) X = ∅ by ext x; simp [doublons,hn x],Finset.card_empty] at hc
      have hne : holeIndex (d := d) X ≠ i := by
        intro h
        have he : (vacant (d := d) X).card = i.val := congrArg Fin.val h
        omega
      simp [dephase,part_apply,hne]
    · simp [dephase,part_apply,hp X hn]

lemma dephase_norm (ψ : Vec d L) :
    (∑ i, ‖dephase ψ i‖^2) = ‖ψ‖^2 := by
  simpa only [dephase,PiLp.norm_sq_eq_of_L2,mul_one] using
    split_price (holeIndex (d := d)) ψ (fun _ => 1)

lemma dephase_term (Z : Perturbation d) (S : Region d L) (ψ : Vec d L) :
    (∑ i, expect (Z.term S) (dephase ψ i)) = expect (Z.term S) ψ := by
  let p : Key d L → HoleIndex d L := fun k =>
    ⟨k.2.val,by rw [torusSites,← card_site]; exact k.2.isLt⟩
  exact split_form (coarsen (respects_term Z S) p) ψ

lemma dephase_local (Z : Perturbation d) (I : Region d L) (ψ : Vec d L) :
    (∑ i, Spin.localZ Z I (dephase ψ i)) = Spin.localZ Z I ψ := by
  unfold Spin.localZ
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => dephase_term Z S ψ

def waveIndex (η : TJConf (V d L)) : HoleIndex d L :=
  ⟨(holes η).card,Nat.lt_succ_of_le (by rw [torusSites,← card_site]; exact Finset.card_le_univ _)⟩

lemma dephase_gauge (g : TJConf (V d L) → ℝ) (ψ : Vec d L) (i : HoleIndex d L)
    (η : TJConf (V d L)) :
    LocalGauge.gauged g (dephase ψ i) η =
      if waveIndex (d := d) η = i then LocalGauge.gauged g ψ η else 0 := by
  have hid : holeIndex (d := d) (emb η) = waveIndex (d := d) η :=
    Fin.ext (congrArg Finset.card (vac_emb (d := d) η))
  simp [LocalGauge.gauged,dephase,part_apply,hid]

lemma dephase_kinetic (g : TJConf (V d L) → ℝ) (I : Region d L) (ψ : Vec d L) :
    (∑ i, kinetic d I (LocalGauge.gauged g (dephase ψ i))) = kinetic d I (LocalGauge.gauged g ψ) := by
  unfold kinetic ordCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_eq_single (waveIndex (d := d) η)]
  · by_cases hx : η e.1 = none
    · by_cases hy : η e.2 = none
      · simp [hx,hy,dephase_gauge]
      have hs : waveIndex (d := d) (swapAt e.1 e.2 η) = waveIndex (d := d) η :=
        Fin.ext (Compare.card_holes_swapAt hx hy)
      simp [hx,hy,dephase_gauge,hs]
    · simp [hx]
  · intro i _ hi
    by_cases hx : η e.1 = none
    · by_cases hy : η e.2 = none
      · simp [hx,hy,dephase_gauge,Ne.symm hi]
      have hs : waveIndex (d := d) (swapAt e.1 e.2 η) = waveIndex (d := d) η :=
        Fin.ext (Compare.card_holes_swapAt hx hy)
      simp [hx,hy,dephase_gauge,hs,Ne.symm hi]
    · simp [hx]
  · simp

lemma dephase_singlets (g : TJConf (V d L) → ℝ) (I : Region d L) (ψ : Vec d L) :
    (∑ i, singlets d I (LocalGauge.gauged g (dephase ψ i))) =
      singlets d I (LocalGauge.gauged g ψ) := by
  unfold singlets qf
  rw [← Finset.sum_div,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases he : holes η = holes ξ
  · have hs : waveIndex (d := d) η = waveIndex (d := d) ξ := Fin.ext (congrArg Finset.card he)
    rw [Finset.sum_eq_single (waveIndex (d := d) ξ)]
    · simp [dephase_gauge,hs]
    · intro i _ hi
      simp [dephase_gauge,hs,Ne.symm hi]
    · simp
  · simp [WeakExchange.Reading.singletMat_eq_zero_of_holes_ne e.1 e.2 he]

lemma dephase_occupation (g : TJConf (V d L) → ℝ) (I : Region d L) (ψ : Vec d L) :
    (∑ i, occupation d I (LocalGauge.gauged g (dephase ψ i))) =
      occupation d I (LocalGauge.gauged g ψ) := by
  unfold occupation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_eq_single (waveIndex (d := d) η)]
  · simp [dephase_gauge]
  · intro i _ hi
    simp [dephase_gauge,Ne.symm hi]
  · simp

theorem dephase_grand (Z : Perturbation d) (aZ R m : ℝ) (I : Region d L)
    {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hp : ψ ∈ projectedSpace (V d L)) :
    (∑ i, localGrandZ Z aZ R m I g (dephase ψ i)) = localGrandZ Z aZ R m I g ψ := by
  have hn (i : HoleIndex d L) : nsq (LocalGauge.gauged g (dephase ψ i)) = ‖dephase ψ i‖^2 :=
    LocalGauge.nsq_gauged hg.sq_one (dephase_sector hp i).1
  simp only [localGrandZ,localGrand,hn,LocalGauge.nsq_gauged hg.sq_one hp,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,
    dephase_kinetic,dephase_singlets,dephase_occupation,dephase_norm,dephase_local]

end FixedU
