-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlanarReference
public import FixedU.StableSign
import all FixedU.StableSign
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange
open HubbardCoexistence.Phys HubbardSurface SquareTJ.Statements2D
namespace Marginal.Square

variable {L h : ℕ} [NeZero L]
  {g : TJConf (V .d2 L) → ℝ} {t : V .d2 L} {u : Occupation .d2 L → ℝ}

def shiftFactor (t : V .d2 L) (η : TJConf (V .d2 L)) := translateGauge t (holes η)

lemma shiftFactor_sq (t : V .d2 L) (η : TJConf (V .d2 L)) : shiftFactor t η ^ 2 = 1 := by
  rw [sq]
  exact translateGauge_sq _ _

lemma move_eq_translate (η : TJConf (V .d2 L)) :
    Spin.moveCfg (d := .d2) t η = translateConf t η := by
  funext z
  obtain ⟨x,rfl⟩ := (Equiv.addLeft t).surjective z
  rw [Spin.add_left_app (d := .d2), Spin.move_apply]
  simp only [translateConf,add_sub_cancel_left]

private lemma planar_coeff_hop (hg : IsLocalGauge (torusGraph Dim.d2.toNat L) g)
    (hu : Spin.shiftSigns (d := .d2) t u)
    {x y : V .d2 L} (ha : (torusGraph Dim.d2.toNat L).Adj x y)
    {η : TJConf (V .d2 L)} {i : Fin 2} (hx : η x = none) (hy : η y = some i) :
    Spin.coeff (d := .d2) g t u (swapAt x y η) *
        shiftFactor t (swapAt x y η) =
      Spin.coeff (d := .d2) g t u η * shiftFactor t η := by
  have he : holeSign (stdSign _) (t+x) (t+y) (Spin.moveCfg (d := .d2) t η) =
      shiftFactor t (swapAt x y η) * shiftFactor t η *
        holeSign (stdSign _) x y η := by
    rw [move_eq_translate,add_comm t x,add_comm t y]
    refine (holeSign_translateConf t x y η).trans ?_
    exact JointState.pairGauge_holeSign (stdSign _) (shiftSignRule t) hx (by simp [hy])
  have hn : holeSign (stdSign (V .d2 L)) x y η ≠ 0 := by
    rw [holeSign_eq_hopAmp]
    intro hz
    have hs := hopAmp_mul_self (stdSign (V .d2 L)) y x (holes η)
    simp [hz] at hs
  have h := Spin.move_sign (d := .d2) hg hu ha hx hy
  rw [he,mul_comm (holeSign (stdSign _) x y η),← mul_assoc,← mul_assoc] at h
  have h' := mul_right_cancel₀ hn h
  change Spin.coeff (d := .d2) g t u (swapAt x y η) * shiftFactor t (swapAt x y η) =
    Spin.coeff (d := .d2) g t u η * shiftFactor t η
  rw [h',mul_assoc _ (shiftFactor t η),← sq,shiftFactor_sq,mul_one]

/-- At fixed vacancy count, the physical translation coefficient agrees
with the gauge of the planar translation up to one constant sign. -/
theorem planar_sign (hL : IsEvenTorusSize L) (h : ℕ)
    (hg : IsLocalGauge (torusGraph Dim.d2.toNat L) g)
    (hu : Spin.shiftSigns (d := .d2) t u) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ η : TJConf (V .d2 L), (holes η).card = h →
      Spin.coeff (d := .d2) g t u η = c * shiftFactor t η := by
  let F := fun η : TJConf (V .d2 L) =>
    Spin.coeff (d := .d2) g t u η * shiftFactor t η
  have hs (η : TJConf (V .d2 L)) : F η * F η = 1 := by
    unfold F
    rw [mul_mul_mul_comm,Spin.coeff_sq (d := .d2) hg hu,one_mul,← sq,shiftFactor_sq]
  have hf : IsLocalGauge (torusGraph Dim.d2.toNat L) (fun η => g η * F η) := by
    refine stable_gauge hg hs ?_ ?_
    · intro x y η i ha hx hy
      exact planar_coeff_hop hg hu ha hx hy
    · intro x η i j hx hji
      have hn : η x ≠ none := by simp [hx]
      have he : shiftFactor t (Function.update η x (some i)) =
          shiftFactor t η :=
        congrArg (translateGauge t) (LocalGauge.holes_update i hn)
      unfold F
      rw [stable_coeff_spin (d := .d2) hg hu hx hji,he]
  by_cases hex : ∃ ξ : TJConf (V .d2 L), (holes ξ).card = h
  · obtain ⟨ξ,hξ⟩ := hex
    refine ⟨F ξ,by rw [sq,hs],?_⟩
    intro η hη
    have hc := torus_reachable (d := .d2) (L := L) (by
      have := hL.1
      omega)
    have he := Marginal.equal_count hc hg hf ξ η (hη.trans hξ.symm)
    change g η * (g η * F η) = g ξ * (g ξ * F ξ) at he
    rw [← mul_assoc,hg.sq_one η,one_mul,← mul_assoc,hg.sq_one ξ,one_mul] at he
    change Spin.coeff (d := .d2) g t u η = F ξ * shiftFactor t η
    rw [← he]
    unfold F
    rw [mul_assoc,← sq,shiftFactor_sq,mul_one]
  · exact ⟨1,one_pow _,fun η hη => (hex ⟨η,hη⟩).elim⟩

/-- Choose the overall sign of each Fock translation to agree with the
pair-gauge convention on the reference sector. -/
theorem exact_signs (ht : IsEvenTorusSize L) (hh : h ≤ torusSites .d2 L)
    {ψ : Vec .d2 L} (hp : ψ ∈ sectorP .d2 L h) (hg : IsLocalGauge (torusGraph Dim.d2.toNat L) g)
    (t : V .d2 L) :
    ∃ u, Spin.shiftSigns (d := .d2) t u ∧
      LocalGauge.gauged g (Spin.pull (Spin.shiftO (d := .d2) t) u ψ) =
        translateWaveC t (LocalGauge.gauged g ψ) := by
  obtain ⟨u,hu⟩ := Swap.gauge_exists (comapSign (Spin.shiftO (d := .d2) t) (stdSign _))
  obtain ⟨c,hc,hs⟩ := planar_sign ht h hg (t := t) hu
  let u' := fun X => c * u X
  have hu' : Spin.shiftSigns (d := .d2) t u' := by
    constructor
    · intro X
      unfold u'
      rw [mul_mul_mul_comm,← sq,hc,hu.1,one_mul]
    · intro a b X hb ha
      unfold u'
      rw [hu.2 _ _ X hb ha,mul_mul_mul_comm c _ c,← sq,hc,one_mul]
  refine ⟨u',hu',?_⟩
  funext η
  rw [Spin.move_gauged (d := .d2) hg,move_eq_translate]
  unfold translateWaveC
  by_cases hη : (holes η).card = h
  · have he : Spin.coeff (d := .d2) g t u' η = translateGauge t (holes η) := by
      calc
        _ = c * Spin.coeff (d := .d2) g t u η := by unfold Spin.coeff u'; ring
        _ = _ := by rw [hs η hη,← mul_assoc,← sq,hc,one_mul]; rfl
    rw [he]
  · have hzero := planar_sector (g := g) hh hp (translateConf t η)
      (by rw [← move_eq_translate, move_holes];exact hη)
    rw [hzero,mul_zero,mul_zero]

end Marginal.Square
end FixedU
