-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.PlanarNet
public import FixedU.PlanarOne
public import FixedU.FlexSupply
public import FixedU.ComplexCollar
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology
open FixedU.Marginal.Square SquareTJ.PlanarZ

set_option maxHeartbeats 1600000 in
theorem planar_budget :
    ∃ B' C' : ℝ, 0 < B' ∧ 0 < C' ∧
    ∀ {L q M r : ℕ} [NeZero L] (D : Grid .d2 L q)
      {R w J b η a c a' c' C₁ C₂ Cw m p μ ξ δ δ₁ δ₂ ε Cr Cs Ct cD G target : ℝ}
      {u : Sites .d2 L → Kind} {g : CWave .d2 L} (K : Cells .d2 L R w) (W : Window)
      (π : Law (Region .d2 L)) (X : Ensemble .d2 L) (β Δ : Sites .d2 L → ℝ),
      0 < J → R = polaronR .d2 (4/J) → 0 < R → 1 ≤ w → 42*w*R ≤ (q:ℝ) →
      0 ≤ b → 0 ≤ η → 2*η ≤ b → δ₁ ≤ b → 0 ≤ a' → 0 ≤ c' → 0 ≤ Cw → 0 ≤ ε →
      a ≤ C₁ → c ≤ Cw/2 → a'*(1+B') ≤ C₁ → a'*C'*3^Dim.d2.toNat+c' ≤ Cw/2 → 10 ≤ r → r+10 ≤ M →
      D.complexAllowed J b M u g → nsq g = 1 → (∀ x, 0 ≤ Δ x) →
      let O := outerRegion .d2 L q u r
      let U := ZCase.hotCore .d2 L q M R C₂ u g r
      ComplexSpinLaw D (fun _ => K) J b η (C₂+1) 2 δ₁ δ₂ M u g β X.ν X.raw (X.cut) →
      SurfaceLaw .d2 R w 10 q O π → (∀ I, 0 < π.weight I → I ⊆ thicken .d2 (2*(q:ℝ)) O) →
      (let ψ_r := Absorb.psiHot q U;
    let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => Absorb.psiHot_mem_Icc q U x;
    let s₁ := (q : ℝ) / R;
    ∃ (S_φ S_ψ : Finset (Sites .d2 L)),
      S_φ ⊆ Absorb.collarBoundary .d2 q O ∧
      S_ψ ⊆ Absorb.ZCase.hotZone .d2 L q M R C₂ u g r ∧
      π.mean (fun I => X.ν.mean (fun σ =>
          (1 - δ) * (Absorb.scalePair (X.cut σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (X.cut σ) ψ_r hψ_r).q W R Iᶜ)) +
        Absorb.ZCase.weightedKinetic .d2 R (Absorb.psiTildeHot q U) g -
        (R ^ 2 * m) * Absorb.ZCase.weightedOccupation (Absorb.psiTildeHot q U) g +
        cD * ∑ Q ∈ eligibleCubes L q M R C₂ u g r, Δ Q -
        Cr * δ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) -
        Cs * Absorb.ZCase.cubeWeight D J g S_φ -
        Cs * Absorb.ZCase.cubeWeight D J g S_ψ -
        Ct * (M : ℝ) ^ 2 * D.complexPayment J u g -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      π.mean (fun I => Flex.activeExterior .d2 R (R ^ 2 * m) Iᶜ (Outside.nonVoidZone .d2 L q u) g)) →
      Payment q R w b a c C₂ (p/J) ξ O β Δ g G →
      G + planarNet D J R m δ ξ M u g π - π.mean (fun I => (boundary .d2 L I).card * nsq g / R^Dim.d2.toNat)
        ≤ target →
      (∀ i, Pair.Replacement W K μ η a' (9*C₂) c' ε ξ q O π.complRegion (kept q U (X.cut i))) →
      ∃ z, ZCase.RadiusCollarInput2D D W (fun _ => K) J b m p μ η 10 C₁ C₂ Cw
        (Cr+1) Cs Ct cD δ ε ξ (2*ξ) ξ M r u g β Δ X.ν (X.cut) π z
          G (planarNet D J R m δ ξ M u g π) target := by
  obtain ⟨B',C',hB',hC',hone⟩ := ZCase.price_planar
  refine ⟨B',C',hB',hC',?_⟩
  intro L q M r _ D R w J b η a c a' c' C₁ C₂ Cw m p μ ξ δ δ₁ δ₂ ε Cr Cs Ct cD G target u g K W π X β Δ
    hJ hRJ hR hw h42 hb hη hηb hδb ha' hc' hcw hε hma hmc hoa hoc hr hrM hf hu hd O U
    hσ hs hloc hred hg hcut hrep
  unfold Payment at hg
  have hconversion : p/J = R^2*R^Dim.d2.toNat*p := by
    have hJ' : R^2 * J = (R^Dim.d2.toNat)⁻¹ := hRJ.symm ▸ polaronR_sq_mul_exchange .d2 hJ
    rw [div_eq_iff hJ.ne',show R^2*R^Dim.d2.toNat*p*J = R^2*J*R^Dim.d2.toNat*p by ring,
      hJ',inv_mul_cancel₀ (by positivity : R^Dim.d2.toNat ≠ 0),one_mul]
  rw [hconversion] at hg
  obtain ⟨z,hz,hpr⟩ := hone D K W π hR hw h42 hb hη (by linarith) hδb ha' hc' hε
    hr hrM hf hu hd hσ hrep
  let S := collarBoundary .d2 q O
  let s := (q:ℝ)/R
  let γ := fun z => ZCase.stateGamma .d2 R C₂ q β g z + Δ z
  let χ := ZCase.pairedCharge2D W (fun _ => K) η C₂ q X.ν (X.cut) β Δ g
  have hsp : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hR
  have hwp := zero_lt_one.trans_le hw
  have hnn := ZCase.pairedCharge2D_nonneg (q := q) W hR D.positive (fun _ => K) η C₂
    X.ν (X.cut) hσ.beta_nonneg hd g
  have hf1 := fee_mono S hsp hwp hb hma hmc (by positivity)
    (g := fun z => min (γ z) (s^Dim.d2.toNat)) (g' := χ)
    (fun x => le_min (add_nonneg (add_nonneg (hσ.beta_nonneg x) (le_max_left _ _)) (hd x)) (by positivity))
    (fun x => ZCase.planar_cap_le W K X.ν (X.cut) β Δ hR hu x)
  have hf2 := fee_mono S hsp hwp hb hoa hoc (by positivity)
    (g := χ) (g' := χ) hnn (fun _ => le_rfl)
  refine ⟨z,hcut,hs,hloc,?_,?_,hz,?_⟩
  · dsimp only
    rw [hu,mul_one]
    refine le_trans ?_ hg
    simp only [collarPayment,χ,γ,S,O,s,Dim.toNat,show (2:ℕ)-1=1 from rfl,pow_one] at hf1 ⊢
    linarith only [hf1]
  · obtain ⟨A,B,ha,hb,hred⟩ := hred
    refine ⟨A,B,ha,hb,?_⟩
    unfold planarNet
    dsimp only [Dim.toNat] at hred ⊢
    linarith only [hred]
  · dsimp only
    rw [hu,mul_one,add_assoc _ _ ((Cw/2/_)*_)]
    simp only [collarPayment,Dim.toNat,show (2:ℕ)-1=1 from rfl,pow_one] at hpr hf2 ⊢
    exact hpr.trans (add_le_add (add_le_add le_rfl hf2) le_rfl)


end WeakExchange.Flex
