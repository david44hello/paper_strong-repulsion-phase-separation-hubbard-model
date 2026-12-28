-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlanarReference
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ

open Filter Topology WeakExchange CellSurface FixedU SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-- The pure-state comparison used by the contour argument. Its two inputs each
have fixed particle number. The necessary dyadic divisor is supplied by the
period of the grid before the measurement. -/
def DyadicJoin (C₀ α c₀ : ℝ) : Prop :=
  ∃ C₂_floor : ℝ, 1 ≤ C₂_floor ∧
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (w : ℝ), C₁ ≤ w →
    ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η₀ ∧
    ∀ (η : ℝ), 0 < η → η ≤ η₀ →
    ∃ Cw δμ : ℝ, 1000 * w ≤ Cw ∧ 0 < δμ ∧
    ∀ (n₀ : ℕ), Cw ≤ (n₀ : ℝ) →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (S : ℝ), Cw ≤ S →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (J : ℝ), 0 < J → R = polaronR .d2 (4/J) →
      ∀ Z : Perturbation .d2, Z.Admissible J C₀ ε₀ → ∀ aZ : ℝ, Spin.ExchangeLimit Z J aZ →
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ (s₀ q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q : ℝ) / R ∈ Set.Icc Cw S →
      ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        Eq31Pointwise (1 / 10) R n₀ s₀ L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (O : Region .d2 L),
        (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        let π_I := Exterior.law hq p l O;
        SurfaceLaw .d2 R w 10 q O π_I →
      ∀ (m p_L ε : ℝ), |R ^ 2 * m - kappaConst .d2| ≤ δμ → p_L ≤ 1 / w ^ 2 → 0 ≤ ε → ε ≤ 1 →
      ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
      MinimumAt (L := L) Z aZ R m p_L g →
      ∀ ψ φ : Vec .d2 L, ∀ h ≤ torusSites .d2 L, ∀ k ≤ torusSites .d2 L, ψ ∈ sectorP .d2 L h → φ ∈ sectorP .d2 L k →
        ‖ψ‖ = 1 → ‖φ‖ = 1 →
        surfaceZ Z aZ R m Finset.univ g φ ≤ (-p_L + ε) * vol .d2 R (Finset.univ : Region .d2 L) →
        let Ψ := LocalGauge.gauged g ψ
        let Φ := LocalGauge.gauged g φ
        let QO := surfaceCubes .d2 q O;
        let s₁ := (q : ℝ) / R;
        let γ₂ := gamma2D_physC p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ;
        (-p_L) * π_I.mean (fun I => vol .d2 R I) -
          ε * vol .d2 R (Finset.univ : Region .d2 L) -
          (C₁ / w + C₁ * nuEmpty2DC p l q K τ η Φ + Cw * nuBad2DC p l q K τ η Φ +
            Cw * nuD2DC p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
          (C₁ / s₁) * (∑ Q ∈ QO, vEmptyNoRead2DC p l q K τ η Finset.univ Ψ Q) -
          (Cw / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (fun I => surfaceZ Z aZ R m I g ψ)

lemma short_small {C₀ ρ e : ℝ} (hC : 0 ≤ C₀) (hr : 0 < ρ) (he : 0 < e) :
    ∀ᶠ R : ℝ in atTop, shortFactor .d2 C₀ / R^Dim.d2.toNat * ρ ≤ e / 4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*shortFactor .d2 C₀*ρ/e)]
    with R h1 h
  have hR : 0 < R := zero_lt_one.trans_le h1
  have hsq : R ≤ R^Dim.d2.toNat := by change R ≤ R^2; nlinarith only [h1]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [(div_le_iff₀ he).mp (h.trans hsq)]

lemma ref_surface_bound {L k : ℕ} [NeZero L] {R J C₀ ε b m aZ pL P η ξ : ℝ}
    {Z : Perturbation .d2} {g : TJConf (V .d2 L) → ℝ} {φ : Vec .d2 L}
    (ht : IsEvenTorusSize L) (hk : k ≤ torusSites .d2 L)
    (hp : φ ∈ sectorP .d2 L k) (hn : ‖φ‖ = 1) (hg : IsLocalGauge (torusGraph 2 L) g)
    (hj : 0 < J) (hr : R = polaronR .d2 (4/J)) (hA : Z.Admissible J C₀ ε)
    (hL : 2*Z.range < L) (hc : 0 ≤ C₀) (ha : |aZ-exchangeDensity 2| ≤ ε) (hb : 0 ≤ b)
    (hd : holeDensity .d2 L k ≤ cutoff .d2 J (8*b))
    (hξ : 0 < ξ) (hε : ε ≤ ξ/8) (hη : η ≤ ξ/8)
    (hprice : shortFactor .d2 C₀ / R^Dim.d2.toNat * rhoStarConst .d2 ≤ ξ / 4)
    (hP : 0 ≤ P) (hclose : |pL-P| ≤ η)
    (hΦ : surfaceZ Z aZ R m Finset.univ g φ ≤
      (-pL+η)*vol .d2 R (Finset.univ : Region .d2 L)) :
    surfaceEnergy .d2 R (R^2*m) Finset.univ (LocalGauge.gauged g φ) ≤
      ξ*vol .d2 R (Finset.univ : Region .d2 L) := by
  refine (unshifted_energy ht hk hp hn hg hj hr hA hL hc ha hb hd hΦ).2.trans ?_
  have hrp : 0 < R := hr.symm ▸ polaronR_pos .d2 (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by unfold vol; positivity)
  linarith only [hξ,hε,hη,hprice,hP,(abs_le.mp hclose).1]

end SquareTJ.PlanarZ
