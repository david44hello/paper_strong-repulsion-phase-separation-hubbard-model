-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.ToPayment
public import FixedU.FlexSupply
public import FixedU.ComplexCollar
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology
open FixedU.Marginal.Reference

def net {L q : ℕ} [NeZero L] (D : Grid .d3 L q) (J R m δ ξ : ℝ) (M : ℕ) (u : Sites .d3 L → Kind)
    (g : CWave .d3 L) (π : Law (Region .d3 L)) :=
  π.mean (fun I => activeExterior .d3 R (R^2*m) Iᶜ (Outside.nonVoidZone .d3 L q u) g) -
    δ*((q:ℝ)/R)^3 * ZCase.cubeWeight D J g (active .d3 L q M u) -
    ξ*vol .d3 R (Finset.univ : Region .d3 L)


set_option maxHeartbeats 1600000 in
theorem join_budget :
    ∃ B' C' : ℝ, 0 < B' ∧ 0 < C' ∧
    ∀ {L q M r : ℕ} [NeZero L] (D : Grid .d3 L q)
      {R w J b η a c a' c' C₁ C₂ Cw m p μ ξ δ δ₁ δ₂ ε Cred G target : ℝ}
      {u : Sites .d3 L → Kind} {g : CWave .d3 L} (K : Cells .d3 L R w) (W : Window)
      (π : Law (Region .d3 L)) (X : Ensemble .d3 L) (β : Sites .d3 L → ℝ),
      0 < J → R = polaronR .d3 (4/J) → 0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) →
      0 ≤ b → 0 ≤ η → 2*η ≤ b → δ₁ ≤ b → 0 ≤ a' → 0 ≤ c' → 0 ≤ Cw → 0 ≤ ε →
      a ≤ C₁ → c ≤ Cw/2 → a'*(1+B') ≤ C₁ → a'*C'*3^Dim.d3.toNat+c' ≤ Cw/2 → 10 ≤ r → r+10 ≤ M →
      D.complexAllowed J b M u g → nsq g = 1 →
      let O := outerRegion .d3 L q u r
      let U := ZCase.hotCore .d3 L q M R C₂ u g r
      ComplexSpinLaw D (fun _ => K) J b η (C₂+1) 1 δ₁ δ₂ M u g β X.ν X.raw (X.cut) →
      SurfaceLaw .d3 R w 10 q O π → (∀ I, 0 < π.weight I → I ⊆ thicken .d3 (2*(q:ℝ)) O) →
      Reduction D W J R m μ C₂ (redVolume Cred) (redBoundary Cred) δ ξ M r u g π X →
      Payment q R w b a c C₂ (p/J) ξ O β g G →
      G + net D J R m δ ξ M u g π - π.mean (fun I => (boundary .d3 L I).card * nsq g / R^Dim.d3.toNat)
        ≤ target →
      (∀ i, Pair.Replacement W K μ η a' C₂ c' ε ξ q O π.complRegion (kept q U (X.cut i))) →
      ∃ z, ZCase.RadiusCollarInput D W (fun _ => K) J b m p μ η 10 C₁ C₂ Cw
        (redVolume Cred + 1) (redBoundary Cred) δ ε ξ (2*ξ) ξ M r u g β X.ν (X.cut) π z
          G (net D J R m δ ξ M u g π) target := by
  obtain ⟨B',C',hB',hC',hone⟩ := ZCase.price_from_replacement .d3
  refine ⟨B',C',hB',hC',?_⟩
  intro L q M r _ D R w J b η a c a' c' C₁ C₂ Cw m p μ ξ δ δ₁ δ₂ ε Cred G target u g K W π X β
    hJ hRJ hR hw h42 hb hη hηb hδb ha' hc' hcw hε hma hmc hoa hoc hr hrM hf hu O U
    hσ hs hloc hred hg hcut hrep
  unfold Payment at hg
  have hconversion : p/J = R^2*R^Dim.d3.toNat*p := by
    have hJ' : R^2 * J = (R^Dim.d3.toNat)⁻¹ := hRJ.symm ▸ polaronR_sq_mul_exchange .d3 hJ
    rw [div_eq_iff hJ.ne',show R^2*R^Dim.d3.toNat*p*J = R^2*J*R^Dim.d3.toNat*p by ring,
      hJ',inv_mul_cancel₀ (by positivity : R^Dim.d3.toNat ≠ 0),one_mul]
  rw [hconversion] at hg
  obtain ⟨z,hz,hpr⟩ := hone D K W π hR hw h42 hb hη (by linarith) hδb ha' hc' hε
    hr hrM hf hu hσ hrep
  let S := collarBoundary .d3 q O
  let s := (q:ℝ)/R
  let γ := ZCase.stateGamma .d3 R C₂ q β g
  let χ := ZCase.pairedCharge .d3 W (fun _ => K) η C₂ q X.ν (X.cut) β g
  have hsp : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hwp := zero_lt_one.trans_le hw
  have hnn := ZCase.pairedCharge_nonneg (q := q) W hR D.positive (fun _ => K) η C₂
    X.ν (X.cut) hσ.beta_nonneg g
  have hf1 := fee_mono S hsp hwp hb hma hmc (by positivity)
    (g := fun z => min (γ z) (s^Dim.d3.toNat)) (g' := χ)
    (fun x => le_min (add_nonneg (hσ.beta_nonneg x) (le_max_left _ _)) (by positivity))
    (fun x => ZCase.cap_le W K X.ν (X.cut) β hR hu x)
  have hf2 := fee_mono S hsp hwp hb hoa hoc (by positivity)
    (g := χ) (g' := χ) hnn (fun _ => le_rfl)
  refine ⟨z,hcut,hs,hloc,?_,?_,hz,?_⟩
  · dsimp only
    rw [hu,mul_one]
    refine le_trans ?_ hg
    simp only [collarPayment,χ,γ,S,O,s,Dim.toNat] at hf1 ⊢
    linarith only [hf1]
  · refine ⟨S,ZCase.hotZone .d3 L q M R C₂ u g r,Finset.Subset.refl _,Finset.Subset.refl _,?_⟩
    unfold Reduction at hred
    unfold net
    dsimp only [cost,Dim.toNat,show 3-2=1 from rfl,pow_one,S,O] at hred ⊢
    linarith only [hred]
  · dsimp only
    rw [hu,mul_one,add_assoc _ _ ((Cw/2/_)*_)]
    exact hpr.trans (add_le_add (add_le_add le_rfl hf2) le_rfl)


end WeakExchange.Flex
