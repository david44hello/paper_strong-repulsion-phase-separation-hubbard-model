-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SurfaceAverage
public import FixedU.MeasuredReference
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface

variable {d : Dim} {L h : ℕ} [NeZero L] {J : ℝ}
  {ψ : Vec d L} {g : TJConf (V d L) → ℝ}
  {t : V d L} {u : Occupation d L → ℝ}

/-- Physical translation preserves every projected particle-number sector. -/
lemma shift_sectorP (t : V d L) (u : Occupation d L → ℝ)
    (hp : ψ ∈ sectorP d L h) :
    Spin.pull (Spin.shiftO (d := d) t) u ψ ∈ sectorP d L h := by
  constructor
  · exact Spin.projected_pull t u hp.1
  · intro X hX
    rw [Spin.pull_apply,hp.2 _ (by rw [Finset.card_map]; exact hX),mul_zero]

/-- Each physical translation preserves the full perturbed reference energy. -/
theorem shift_energy (ht : IsEvenTorusSize L) (hj : 0 < J)
    (Z : Perturbation d) (aZ m : ℝ)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : Spin.shiftSigns (d := d) t u)
    (hp : ψ ∈ projectedSpace (V d L)) :
    let R := polaronR d (4/J)
    surfaceZ Z aZ R m Finset.univ g (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
      surfaceZ Z aZ R m Finset.univ g ψ := by
  intro R
  let φ := Spin.pull (Spin.shiftO (d := d) t) u ψ
  have hφ : φ ∈ projectedSpace (V d L) := Spin.projected_pull t u hp
  have hn : ‖φ‖ = ‖ψ‖ := Spin.pull_norm hu ψ
  have hk : kinetic d Finset.univ (LocalGauge.gauged g φ) =
      kinetic d Finset.univ (LocalGauge.gauged g ψ) := by
    rw [kinetic_univ,kinetic_univ]
    change (∑ x, Spin.rowCost (d := d) (LocalGauge.gauged g φ) x) =
      ∑ x, Spin.rowCost (d := d) (LocalGauge.gauged g ψ) x
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t)
      (Spin.rowCost (d := d) (LocalGauge.gauged g ψ)))
    exact Finset.sum_congr rfl fun x _ => Spin.move_row hg hu hp x
  have ho : occupation d Finset.univ (LocalGauge.gauged g φ) =
      occupation d Finset.univ (LocalGauge.gauged g ψ) := by
    rw [Spin.occ_singletons Finset.univ (LocalGauge.gauged g φ),
      Spin.occ_singletons Finset.univ (LocalGauge.gauged g ψ)]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t)
      (fun x => occupation d {x} (LocalGauge.gauged g ψ)))
    exact Finset.sum_congr rfl fun x _ => Spin.translate_vacancy hg hu hp x
  have hi : Spin.partValue Finset.univ (Spin.terms Z J φ) =
      Spin.partValue Finset.univ (Spin.terms Z J ψ) := by
    simp only [Spin.partValue,Finset.subset_univ,ite_true]
    refine Eq.trans ?_ (Equiv.sum_comp (Spin.shiftS (d := d) t) (Spin.terms Z J ψ))
    exact Finset.sum_congr rfl fun S _ => Spin.translate_projected hu Z J hp S
  change surfaceZ Z aZ R m Finset.univ g φ = _
  rw [surface_torus ht,surface_torus ht,
    Spin.regional_identity hj hg hφ,Spin.regional_identity hj hg hp,
    hk,ho,hi,hn]

end FixedU
