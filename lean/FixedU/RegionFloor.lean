-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ScaledLeaf
public import FixedU.ChainZ
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L q M : ℕ} [NeZero L] {J b m p c ξ aZ : ℝ}
    {Z : Perturbation d} {r : Reading d L q}

/-- The normalized comparison before the measurement tree is used.
Any wave with the indicated local labels is allowed. -/
def RegionBound (Z : Perturbation d) (J b m p c ξ aZ : ℝ)
    (D : Grid d L q) (M : ℕ) : Prop :=
  let R := polaronR d (4/J)
  ∀ (u : V d L → Kind), (∀ a ∈ corners d L q, ¬ (u a).rich →
    ∀ z ∈ corners d L q, near (d := d) q M a z → u z ≠ .unread) →
  ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorP d L h, ‖ψ‖ = 1 →
    (∀ X, ψ X ≠ 0 → ∀ a ∈ corners d L q, D.fits J b (u a) a (vacant (d := d) X)) →
    ∀ g : TJConf (V d L) → ℝ, IsLocalGauge (torusGraph d.toNat L) g →
      -(R^2*p) * ((torusSites d L:ℝ) - Grid.nonfull d L q u) +
        R^2*(2*c)*(∑ X, ‖ψ X‖^2 * D.pay J u (vacant (d := d) X)) -
        ξ * vol d R (Finset.univ : Region d L) ≤ localGrandZ Z aZ R m Finset.univ g ψ

lemma scaled_of_region (hl : r.legal J b M)
    (hf : RegionBound Z J b m p c ξ aZ r.grid M) :
    ScaledFloor Z J m p c ξ aZ r := by
  intro i h hh ψ hp h1 hψ
  exact hf (r.labels i) (hl i).2 h hh ψ hp h1 fun X hn =>
    (hl i).1 _ (fun hz => hn (hψ X hz))

def Regional (Z : Perturbation d) (J b m p c aZ : ℝ) (q M : ℕ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ (hL : q ∣ L) (h₂ : 2*q ≤ L),
      RegionBound Z J b m p c ξ aZ (symGrid d L q hL h₂) M

theorem plan_of_regional (hj : 0 < J) (hb : 0 < b)
    (ha : Spin.ExchangeLimit Z J aZ) (hf : Regional Z J b m p c aZ q M) :
    PlanFloor Z J b m p c q M := by
  intro k η hη
  filter_upwards [scaled_to_finite (q := q) hj ha m p c hη,
    hf (η/(2*J)) (by positivity)] with L h1 h2
  intro inst ht hL h₂ _
  exact h1 ht _ (scaled_of_region (reading_legal _ hb _ _ _) (h2 ht hL h₂))

end FixedU
