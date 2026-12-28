-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The  estimates for complex amplitudes.
module

public import FixedU.ComplexCollar
public import FixedU.ContourExterior
public import FixedU.ShiftedScale
public import WeakExchange.Absorb
import all WeakExchange.Absorb
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder


namespace Absorb.ZCase
open FixedU HubbardCoexistence.Phys

theorem payment_gauged {d : Dim} {L q : ℕ} [NeZero L] (D : Grid d L q) (J : ℝ)
    (u : Sites d L → Kind) {g : TJConf (V d L) → ℝ}
    (hg : IsLocalGauge (torusGraph d.toNat L) g) {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) :
    D.complexPayment J u (LocalGauge.gauged g ψ) =
      ∑ X, ‖ψ X‖^2 * D.pay J u (vacant (d := d) X) := by
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) fun η => ?_
  · have hz : ψ X = 0 := hp X fun hd => hx (exists_emb_of_noDouble hd)
    simp [hz]
  · simp only [LocalGauge.gauged,vac_emb (d := d),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,sq (g η),hg.sq_one,one_mul]

/-- The input for Section 6. The cut and the separate one-sided bounds
are stated on the same wave and at the same measured surface. -/
structure Section45Z (C₀ : ℝ) where
  b_lim : ℝ
  c_T : ℝ
  c_pay : ℝ
  A : ℝ
  C₂_floor : ℝ
  C_β : ℝ
  C_red1 : ℝ
  C_red2 : ℝ
  hb_lim_pos : 0 < b_lim
  hb_lim_lt : b_lim ≤ 1 / 8
  hc_T : 0 < c_T
  hc_pay : 0 < c_pay
  hA : 0 ≤ A
  hC₂_floor : 1 ≤ C₂_floor
  hC_β : 0 ≤ C_β
  hCred1 : 0 ≤ C_red1
  hCred2 : 0 ≤ C_red2
  /-- Given `C₂ ≥ C₂_floor` (chosen via `hot_kinetic_excess`), `b ∈ (0, b_lim]`, and `w ≥ C₁`,
  there exist period parameter `ρ ∈ (0, 1/2]`, threshold `η₀ > 0`, and for any `η ∈ (0, η₀]`
  constants `Cw ≥ 1000 * w`, `c_cell > 0`, and lower scale `s_base ≥ 1` such that for any
  `M ≥ 20`, upper scale `S ≥ s_base`, and arbitrarily small `δ_red, δ_out, δ_β > 0`, for all
  `R ≥ R₀` and `L` eventually large, the finite Section 4–5 witnesses exist with total `o(1) V`
  error bounded by any prescribed `ξ_tot > 0`. -/
  inputs :
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (b : ℝ), 0 < b → b ≤ b_lim →
    ∀ (w : ℝ), C₁ ≤ w →
      ∃ (ρ η₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
        ∀ (η : ℝ), 0 < η → η ≤ η₀ →
          ∃ (Cw c_cell s_base : ℝ), 1000 * w ≤ Cw ∧ 0 < c_cell ∧ 1 ≤ s_base ∧
            ∀ (M : ℕ), 20 ≤ M →
            ∀ (S : ℝ), max s_base Cw ≤ S →
            ∀ (δ_red δ_out δ_β : ℝ), 0 < δ_red → δ_red ≤ 1 / 2 → 0 < δ_out → 0 < δ_β →
              ∃ ε R₀ : ℝ, 0 < ε ∧ 1 ≤ R₀ ∧
                ∀ (J : ℝ), 0 < J → R₀ ≤ polaronR Dim.d3 (4 / J) →
                ∀ (q : ℕ), 0 < q → CorrectPeriod (polaronR Dim.d3 (4 / J)) ρ q →
                  width Dim.d3 J q ∈ Set.Icc (max s_base Cw) S →
                ∀ Z : Perturbation .d3, Z.Admissible J C₀ ε →
                ∀ e : ℝ → ℝ, HasLimit .d3 (Z.excess J) e → ConvexOn ℝ (Set.Icc 0 1) e →
                ∀ (m : ℝ), Supports e (cutoff Dim.d3 J (8 * b)) m →
                ∃ aZ, Spin.ExchangeLimit Z J aZ ∧
                ∀ (ξ_tot : ℝ), 0 < ξ_tot →
                  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
                  ∀ (D : Grid Dim.d3 L q), ∀ h ≤ torusSites Dim.d3 L,
                  ∀ (u : Sites Dim.d3 L → Kind) (ψ : Vec .d3 L) (v : TJConf (V .d3 L) → ℝ),
                    ψ ∈ sectorP .d3 L h → ‖ψ‖ = 1 → IsLocalGauge (torusGraph 3 L) v →
                    let g := LocalGauge.gauged v ψ
                    D.complexAllowed J b M u g →
                    let R := polaronR Dim.d3 (4 / J);
                    ∃ (n_σ : ℕ) (W : Window) (μ : ℝ)
                      (K : Fin n_σ → Cells Dim.d3 L R w)
                      (T : Pair Dim.d3 L → Sites Dim.d3 L → ℝ)
                      (β : Sites Dim.d3 L → ℝ) (π_σ : Law (Fin n_σ))
                      (p_raw p_trunc : Fin n_σ → Pair Dim.d3 L)
                      (π_I : Radii M → Law (Region Dim.d3 L))
                      (p_rep : Radii M → Fin n_σ → Region Dim.d3 L → Pair Dim.d3 L)
                      (G H : Radii M → ℝ) (ε_star ξ_glue ξ_red ξ_one ξ_T : ℝ),
                      (1 - δ_red) * ε_star ≤ δ_red / 4 ∧
                      0 ≤ ξ_one ∧ 0 ≤ ξ_T ∧
                      ξ_glue + ξ_red + ξ_one + ξ_T ≤ ξ_tot ∧
                      CubeBudget D W K μ η C₂ b c_T c_pay c_cell ξ_T T ∧
                      ComplexSpinLaw D K J b η C₂ C_β δ_out δ_β M u g β π_σ p_raw p_trunc ∧
                      ∀ r : Radii M,
                        RadiusCollarInput D W K J b m
                          (pressure e (cutoff Dim.d3 J (8 * b)) m)
                          μ η A C₁ C₂ Cw C_red1 C_red2 δ_red ε_star
                          ξ_glue ξ_red ξ_one M r.1 u g β π_σ p_trunc (π_I r) (p_rep r)
                          (G r) (H r) (localGrandZ Z aZ R m Finset.univ v ψ)

end Absorb.ZCase
end WeakExchange
