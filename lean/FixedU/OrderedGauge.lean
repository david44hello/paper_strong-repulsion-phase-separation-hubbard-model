-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- choose_gauge adapts Phys.exists_localGauge from the Apache-2.0 LocalGauge.lean
-- to a regional sign ordering. The adapted proof retains that license.
module

public import FixedU.JointRead
public import WeakExchange.JointPhase
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState

namespace Marginal
variable {W : Type} [Fintype W] [DecidableEq W]

def assembledGauge (I : Finset W) (h : Finset (W × Fin 2) → ℝ) (w : W → ℝ)
    (η : TJConf W) := regionGauge I η * (h (emb η) * (∏ x ∈ holes η, w x))

open LocalGauge in
/-- Choose the electron ordering to put the retained orbitals first, with
the same site ordering as the reduced density matrix. This is the local
gauge construction of Phys.exists_localGauge in the new ordering. -/
theorem choose_gauge (G : SimpleGraph W) [DecidableRel G.Adj] (hb : Bipartite G)
    (I : Finset W) :
    ∃ (gF : Finset (W × Fin 2) → ℝ) (w : W → ℝ),
      Swap.Gauge (liftSign (regionGlueSign I)) gF ∧ (∀ x, w x * w x = 1) ∧
      IsLocalGauge G (assembledGauge I gF w) := by
  unfold assembledGauge
  obtain ⟨ε, hε⟩ := hb
  let s := stdSign (W × Fin 2)
  let s' := regionGlueSign I
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign s') s
  let w : W → ℝ := fun z => colSign s' z * colourSign ε z
  have hw : ∀ z, w z * w z = 1 := fun z => by
    linear_combination (colourSign ε z * colourSign ε z) * colSign_mul_self s' z +
      colourSign_mul_self ε z
  let gV : Finset W → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  have hF : Swap.Gauge (liftSign (regionGlueSign I)) gF := by
    refine ⟨hgF,?_⟩
    intro a b X hb' ha
    rw [hhop a b X hb' ha,← mul_assoc, mul_mul_mul_comm (gF (hopTo a b X)),
      hgF,hgF,one_mul,one_mul]
  refine ⟨gF,w,hF,hw,⟨fun η => ?_, ?_, ?_⟩, ?_⟩
  · rw [mul_mul_mul_comm,regionGauge_sq,one_mul]
    linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  · intro x y η σ hadj hx hy
    have hxS : (x, σ) ∉ emb η := by simp [hx]
    have hyS : (y, σ) ∈ emb η := by simp [hy]
    have hxh : x ∈ holes η := by simp [hx]
    have hyh : y ∉ holes η := by simp [hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp s' x y (holes η)ᶜ * holeSign s' x y η = -(colSign s' y * colSign s' x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl s' hxh hyh
    have h3 : holeSign s' x y η * holeSign s' x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h4 : hopAmp s' x y (holes η)ᶜ =
        gV (holes (swapAt x y η)) * gV (holes η) * holeSign s' x y η := by
      have h5 := colourSign_mul_of_ne (hε x y hadj)
      rw [h1]
      change _ = colSign s' y * colourSign ε y * (colSign s' x * colourSign ε x) * _
      linear_combination (-hopAmp s' x y (holes η)ᶜ) * h3 + holeSign s' x y η * h2 -
        (holeSign s' x y η * colSign s' y * colSign s' x) * h5
    rw [mul_mul_mul_comm (regionGauge I _),mul_comm (regionGauge I _ * _),mul_assoc,← regionGauge_holeSign I hx (by simp [hy])]
    change _ = gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)) * _
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign s' hx hy, emb_swapAt_hop hx hy, h4]
    ring
  · intro x y η σ τ hadj hx hy hτσ
    have hxy : x ≠ y := G.ne_of_adj hadj
    have hxS : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have hyS : (y, σ) ∈ emb η := by simp [hy]
    have hxS' : (x, τ) ∈ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, hx, hxy]
    have hyS' : (y, τ) ∉ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, hy, hxy.symm, hτσ, hτσ.symm]
    have h1 := hopAmp_liftSign_exchange s' hxy hx hy hτσ
    rw [mul_mul_mul_comm (regionGauge I _),regionGauge_holes I (holes_swapAt_exchange (by simp [hx]) (by simp [hy])),regionGauge_sq,one_mul]
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)))
    rw [hhop _ _ _ hyS hxS, hhop _ _ _ hxS' hyS', emb_swapAt_exchange hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy])]
    have h2 := hgF (hopTo (x, σ) (y, σ) (emb η))
    have h3 := hgV (holes η)
    set A := gF (hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)))
    set B := gF (hopTo (x, σ) (y, σ) (emb η))
    set C := gF (emb η)
    linear_combination (A * C * (B * B)) * h1 - (A * C) * h2 + (A * C) * h3
  · intro x η σ τ hx hτσ
    have hxS : (x, τ) ∈ emb η := by simp [hx]
    have hxS' : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    rw [mul_mul_mul_comm (regionGauge I _),regionGauge_holes I (holes_update σ (by simp [hx])),regionGauge_sq,one_mul]
    change _ = gF (emb (Function.update η x (some σ))) * gV (holes (Function.update η x (some σ))) *
      (gF (emb η) * gV (holes η))
    rw [hhop _ _ _ hxS hxS', hopAmp_liftSign_spin s' σ hx, emb_update σ hx,
      holes_update σ (by simp [hx])]
    linear_combination (-(gF (hopTo (x, σ) (x, τ) (emb η)) * gF (emb η))) * hgV (holes η)


lemma orbital_signs (I : Finset W) :
    Swap.LocalSigns (I ×ˢ (Finset.univ : Finset (Fin 2))) (liftSign (regionGlueSign I)) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy ⟨z,k⟩ hz
  simp only [Finset.mem_product,Finset.mem_univ,and_true] at hx hy hz
  have h (a : W) (ha : a ∈ I) : (regionGlueSign I).sgn z a = 1 :=
    Tensor.glue_rl (regionEquiv I) _ _ ⟨z,Finset.mem_compl.mpr hz⟩ ⟨a,ha⟩
  have hzx : z ≠ x := by rintro rfl; contradiction
  have hzy : z ≠ y := by rintro rfl; contradiction
  simp [liftSign,hzx,hzy,h x hx,h y hy]

end Marginal

end FixedU
