-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Planar reduction and perturbed contour, using the scales of SquareTJ.Assembly2D.
module

public import FixedU.PlanarBudget
public import FixedU.PlanarLeaf
public import FixedU.PlanarReduction
public import FixedU.PlanarLaw
public import SquareTJ.CollarGridPrice2D
public import WeakExchange.AbsorbBudget
public import WeakExchange.ExteriorPeriods
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ

open Filter Topology WeakExchange WeakExchange.Absorb WeakExchange.Exterior CellSurface
open SquareTJ.Statements2D FixedU FixedU.Marginal.Square
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface
open scoped BigOperators

/-- Remaining surface estimate on the actual contours used in the leaf.
The dyadic period is fixed before the small-error choices. -/
def SurfaceAt (α c₀ C₀ b₀ : ℝ) (s : ℕ → ℝ → ℕ) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧
    ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
      ∀ b : ℝ, 0 < b → b ≤ b₀ → b < 1 / 8 → ∀ w : ℝ, a ≤ w →
      ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ c : ℝ, 1000 * w ≤ c ∧
      ∃ n_glue : ℕ, 1 ≤ n_glue ∧ c ≤ (n_glue : ℝ) ∧
      ∀ M : ℕ, 20 ≤ M → ∀ S : ℝ, c ≤ S →
      ∀ n : ℕ, n_glue ≤ n →
      ∀ ε : ℝ, 0 < ε → ∃ τ_glue : ℝ, 0 < τ_glue ∧ τ_glue ≤ ε ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ_glue →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ᶠ R : ℝ in atTop,
        let l := smallCellSide2D R
        let l₁ := largeCellSide2D R c₀ w
        ∀ {J ε : ℝ}, 0 < J → R = polaronR .d2 (4/J) → 0 < ε → ε ≤ ε₀ →
        ∀ Z : Perturbation .d2, Z.Admissible J C₀ ε →
        ∀ aZ : ℝ, Spin.ExchangeLimit Z J aZ → |aZ-exchangeDensity 2| ≤ ε →
        ∀ e : ℝ → ℝ, HasLimit .d2 (Z.excess J) e →
        ∀ m : ℝ, Supports e (cutoff .d2 J (8*b)) m →
        ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q : ℝ) / R ∈ Set.Icc c S →
          NoReadGeometry2D R w q l l₁ →
        ∀ (W : Window), W.n = n → W.s = s n R → W.α = α → W.δ = 1 / 16 →
        ∀ ξ : ℝ, 0 < ξ →
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
        ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
        ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
        ∀ h ≤ torusSites .d2 L, ∀ (u : Sites .d2 L → Kind) (ψ : Vec .d2 L)
          (v : TJConf (V .d2 L) → ℝ), ψ ∈ sectorP .d2 L h → ‖ψ‖ = 1 →
          IsLocalGauge (torusGraph 2 L) v →
          let g := LocalGauge.gauged v ψ
          D.complexAllowed J b M u g →
        ∀ r : ℕ, 10 ≤ r → r + 10 ≤ M →
          let O := outerRegion .d2 L q u r
          let π := law hq p l O
          let β := betaNoRead2DC p l q K τ η (Outside.nonVoidZone .d2 L q u) g
          let Δ := D_pos_physC p₁ l₁ q W R g
          Payment q R w b a c C₂ (pressure e (cutoff .d2 J (8*b)) m / J) ξ O β Δ g
            (π.mean (fun I => surfaceZ Z aZ R m I v ψ))

/-- The reference and contour estimates must use the same sequence of ranges. -/
def SurfaceLower (α c₀ C₀ : ℝ) : Prop :=
  ∀ {H_T cT b₀ cp : ℝ} (_hHT : 0 < H_T) (hcT : 0 < cT) (_hb₀ : 0 < b₀) (_hb₈ : b₀ ≤ 1 / 8)
    {s : ℕ → ℝ → ℕ}
    (hs : ∀ n : ℕ, 1 ≤ n →
      Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2 ^ n * s n R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2 ^ m) ∧
      Tendsto (fun R : ℝ => R ^ 2 * Balanced.balancedMu .d2 R n (s n R)) atTop (𝓝 (kappaConst .d2)) ∧
      Tendsto (fun R : ℝ => R ^ Dim.d2.toNat * fermiRho .d2 n (s n R) (Balanced.balancedMu .d2 R n (s n R)))
        atTop (𝓝 (rhoStarConst .d2)))
    (hbud : ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
      ∃ c_cell S_bud : ℝ, 0 < c_cell ∧ 1 ≤ S_bud ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
        1 - thetaVal .d2 ≤ W.α → balanced .d2 R μ W.n W.s →
      ∀ q : ℕ, 0 < q → S_bud ≤ (q : ℝ) / R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (K : Cells .d2 L R w) (D : Grid .d2 L q),
        K.offset = 0 → ∀ (C : ℝ), (3 : ℝ) ^ Dim.d2.toNat * H_T ≤ C →
        ∀ (ι : Type), CubeBudget D W (fun _ : ι => K) μ η C b cT cp c_cell ε
          (fun p => Period.budget p K W μ η H_T c_cell q)),
      SurfaceAt α c₀ C₀ b₀ s

lemma noread_geometry_2D {R c₀ w S : ℝ} {q : ℕ}
    (hc₀ : 0 < c₀) (hR : 1600 ≤ R) (hRw : 1600 * w / c₀ ≤ R) (hw : 1 ≤ w)
    (hr : 2 ≤ root R) (hrS : 2 * S ≤ root R)
    (hq : 1000 * w ≤ (q : ℝ) / R) (hS : (q : ℝ) / R ≤ S) :
    NoReadGeometry2D R w q (smallCellSide2D R) (largeCellSide2D R c₀ w) := by
  have hp : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have ht : 0 < root R := by linarith
  have h1 : 1 ≤ root R := by linarith
  have hcb := ceil_bounds h1 9
  have hl : 1 ≤ smallCellSide2D R := by
    unfold smallCellSide2D Exterior.side
    exact_mod_cast (one_le_pow₀ h1).trans hcb.1
  have hside_ratio : (smallCellSide2D R : ℝ) / R ≤ 2 / root R := by
    unfold smallCellSide2D Exterior.side
    rw [div_le_div_iff₀ hp ht]
    have hpow : root R ^ 20 = R := root_pow hp.le
    have h10 : root R ^ 9 * root R = root R ^ 10 := by ring
    have h10_le : root R ^ 10 ≤ root R ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
    calc (⌈root R ^ 9⌉₊ : ℝ) * root R ≤ (2 * root R ^ 9) * root R :=
          mul_le_mul_of_nonneg_right hcb.2 ht.le
      _ = 2 * (root R ^ 10) := by ring
      _ ≤ 2 * (root R ^ 20) := by linarith
      _ = 2 * R := by rw [hpow]
  have hsqrt_pos : 0 < Real.sqrt (w * R / c₀) := Real.sqrt_pos.mpr (by positivity)
  have hceil1 : 1 ≤ ⌈Real.sqrt (w * R / c₀)⌉₊ := Nat.one_le_ceil_iff.mpr hsqrt_pos
  have hl₁ : 1 ≤ largeCellSide2D R c₀ w := by
    unfold largeCellSide2D; omega
  have hlo : (smallCellSide2D R : ℝ) ≤ R := by
    have := hside_ratio.trans (div_le_one_of_le₀ hr ht.le)
    linarith [(div_le_iff₀ hp).mp this]
  have hsqrt_le : Real.sqrt (w * R / c₀) ≤ R / 40 := by
    have hsq : w * R / c₀ ≤ (R / 40) ^ 2 := by
      have h1' : 1600 * (w / c₀) ≤ R := by linarith [show 1600 * w / c₀ = 1600 * (w / c₀) by ring]
      have h2' := mul_le_mul_of_nonneg_right h1' hp.le
      nlinarith [show 1600 * (w / c₀) * R = 1600 * (w * R / c₀) by ring]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hlo₁ : (largeCellSide2D R c₀ w : ℝ) ≤ R := by
    unfold largeCellSide2D
    push_cast
    have hc : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ Real.sqrt (w * R / c₀) + 1 :=
      (Nat.ceil_lt_add_one hsqrt_pos.le).le
    linarith
  have hhi : 1000 * w * R ≤ (q : ℝ) := (le_div_iff₀ hp).mp hq
  have hR' : R ≤ w * R := le_mul_of_one_le_left hp.le hw
  refine ⟨hl, hl₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : 8 * (smallCellSide2D R : ℝ) ≤ q)
  · exact_mod_cast (by linarith : 8 * (largeCellSide2D R c₀ w : ℝ) ≤ q)
  · unfold loopLen Dim.toNat
    push_cast
    linarith
  · unfold loopLen Dim.toNat
    push_cast
    linarith
  · linarith
  · refine (mul_le_mul hside_ratio hS (by positivity) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    linarith

lemma aligned_eventually_2D {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (S : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {L q : ℕ} [NeZero L], w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      CorrectPeriod R ρ q → q ∣ L →
      ∃ K : Cells .d2 L R w, K.k ∣ q ∧ K.offset = 0 := by
  filter_upwards [eventually_ge_atTop (8 * S / w / ρ), eventually_gt_atTop (0 : ℝ)] with R h hr
  intro L q _ hlo hhi hp hl
  exact aligned_cells .d2 hr hw hlo hhi (by rw [mul_comm ρ]; exact (div_le_iff₀ hρ).mp h) hp hl

/-! ### Main 2D exterior assembly theorem (`B1–B3` fixed: `PartDraw` 50/50, `ExactCosts`, `n = max`, `τ ≤ δ`, `D_pos_phys`) -/

set_option maxHeartbeats 2400000 in
/-- Assemble the three planar comparisons at common scales and on one scalar wave. -/
theorem package {α c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (hred2 : ReductionEstimate α c₀) (hglue2 : SurfaceLower α c₀ C₀) :
    Nonempty (ZCase.Section7Z C₀) := by
  have hα1 : α ≤ 1 := by
    have : α < 0.875 / 1.875 := by simpa [alphaMax2D, HubbardPlane.alpha2] using hα_lt
    linarith
  have hα_th : 1 - thetaVal .d2 ≤ α := by
    have : (0.466 : ℝ) ≤ α := hα
    norm_num [thetaVal]; linarith
  have hα_pos : 0 < α := by
    have : (0.466 : ℝ) ≤ α := hα
    linarith
  obtain ⟨H_T, cT, b₀, cp, hHT, hcT, hb₀, hb₈, hcp, s, hs, hbud⟩ := torus_cube_budgets .d2
  obtain ⟨B', C', hB', hC', hjoin⟩ := Flex.planar_budget
  obtain ⟨C_red1, C_red2, C_red3, c_D, hCred1, hCred2, hCred3, hcD, hred⟩ := hred2
  obtain ⟨H_m, hHm, hmany⟩ := hglue2 hHT hcT hb₀ hb₈ hs hbud
  obtain ⟨H_o, _, hone2⟩ := Collar2D.TruncatedPair.grid_replacement α
  let H₀ : ℝ := max (max H_m H_o) ((3 : ℝ) ^ Dim.d2.toNat * H_T)
  have hH₀ : 1 ≤ H₀ := hHm.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨⟨b₀ / 2, cT, cp, 10, H₀, 2, C_red1+1, C_red2, C_red3, c_D,
    by positivity, by linarith, hcT, hcp, by norm_num, hH₀, by norm_num,
    by linarith only [hCred1], hCred2, hCred3, hcD, ?_⟩⟩
  intro C₂ hC₂
  have hC₂_ge1 : 1 ≤ C₂ := hH₀.trans hC₂
  have hthr : (3 : ℝ) ^ Dim.d2.toNat * H_T ≤ C₂ := (le_max_right _ _).trans hC₂
  obtain ⟨a, ha, hga⟩ := hmany C₂ ((le_max_left _ _).trans ((le_max_left _ _).trans hC₂))
  have h_o : H_o ≤ C₂ := (le_max_right _ _).trans ((le_max_left _ _).trans hC₂)
  obtain ⟨a', ha', hoa⟩ := hone2 (9 * C₂) (by linarith only [h_o,hC₂_ge1])
  let C₁ : ℝ := max (max a a') (a' * (1 + B'))
  have h₁ : a ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have h₁' : a' ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₁, ha.trans h₁, ?_⟩
  intro b hb hb_lim w hw
  have hb8 : b < 1 / 8 := by linarith
  have hw1 : 1 ≤ w := (ha.trans h₁).trans hw
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  obtain ⟨ηT, hηT, hbt⟩ := hbud b hb (by linarith)
  obtain ⟨ρg, ηg, hρg, hρg', hηg, hgt⟩ := hga b hb (by linarith only [hb_lim,hb₀]) hb8 w (h₁.trans hw)
  obtain ⟨ρo, ηo, hρo, hρo', hηo, hot⟩ := hoa w (h₁'.trans hw)
  refine ⟨max ρo ρg, min (min ηT ηg) (min ηo (b / 2)), lt_max_of_lt_left hρo,
    max_le hρo' hρg', by positivity, ?_⟩
  intro η hη he
  obtain ⟨h₀, h₀'⟩ := le_min_iff.mp he
  obtain ⟨c_cell, S₀, hc_cell, hS₀, hbt'⟩ := hbt η w hη (le_min_iff.mp h₀).1 hw1
  obtain ⟨c, hc, n_glue, hn_glue1, _, hgc⟩ := hgt η hη (le_min_iff.mp h₀).2
  obtain ⟨c', hc', hoc⟩ := hot η hη (le_min_iff.mp h₀').1
  have hηb : 2*η ≤ b := by linarith [(le_min_iff.mp h₀').2]
  let Cw : ℝ := max (max c c') (2 * max (c) (a' * C' * 3 ^ Dim.d2.toNat + c'))
  have hcw : c ≤ Cw := (le_max_left _ _).trans (le_max_left _ _)
  have hcw' : c' ≤ Cw := (le_max_right _ _).trans (le_max_left _ _)
  have hd : max c (a' * C' * 3 ^ Dim.d2.toNat + c') ≤ Cw / 2 :=
    (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr (le_max_right _ _)
  refine ⟨Cw, c_cell, S₀, hc.trans hcw, hc_cell, hS₀, ?_⟩
  intro M hM S hS δ_red δ_out δ_β hδ_red hδ_half hδ_out hδ_β
  have hcS : c ≤ S := hcw.trans ((le_max_right _ _).trans hS)
  have hcS' : c' ≤ S := hcw'.trans ((le_max_right _ _).trans hS)
  have h1000S : 1000 * w ≤ S := hc.trans hcS
  -- Choose `n = max n_red n_glue` (`≥ δ_red⁻³` and `≥ C_w`) and `τ = τ_glue ≤ τ_red ≤ δ_red`:
  obtain ⟨n_red, τ_red, hn_red1, _, hτ_red_pos, _, hred_nt⟩ :=
    hred C₂ hC₂_ge1 b hb hb8 w hw1 η hη M hM S h1000S δ_red hδ_red hδ_half
  let n : ℕ := max n_red n_glue
  have hn1 : 1 ≤ n := hn_red1.trans (le_max_left _ _)
  have hn_red_le : n_red ≤ n := le_max_left _ _
  have hn_glue_le : n_glue ≤ n := le_max_right _ _
  obtain ⟨hslow, hs_top, hstop, _, _, _⟩ := hs n hn1
  have heq31 : Eq31Scales (1 / 10) n (s n) :=
    eq31Scales_of_slowScale (by norm_num) hslow hs_top hstop
  obtain ⟨τ, hτ_pos, hτ_le_red, hcmp_τ⟩ := hgc M hM S hcS n hn_glue_le τ_red hτ_red_pos
  obtain ⟨eg,heg,hcmp⟩ := hcmp_τ τ hτ_pos le_rfl
  have hred_ev := hred_nt n hn_red_le τ hτ_pos hτ_le_red (s n) heq31
  have hspin_ev := noReadSpinLaw2D hc₀ (C₂ + 1) (by linarith) b hb hb8 w hw1 η hη M hM S h1000S τ
    δ_red (min δ_out b) δ_β hτ_pos hδ_red hδ_half (lt_min hδ_out hb) hδ_β
  obtain ⟨Ro, hRo, hrep⟩ := hoc S hcS' (δ_red / 4) (by positivity)
  let μ : ℝ → ℝ := fun R => Balanced.balancedMu .d2 R n (s n R)
  have hRo0 : 0 < Ro := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R : ℝ) := by
    obtain ⟨j, hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  obtain ⟨R₀, h₀R⟩ := eventually_atTop.1
    ((((((((((hbt' n hn1).and hcmp).and hred_ev).and hspin_ev).and
      (aligned_eventually_2D hw0 hρo S)).and hsen).and
      (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0)))).and
      (eventually_ge_atTop (max Ro (max 1600 (1600 * w / c₀))))).and
      (root_grows.eventually_ge_atTop (max 2 (2 * S)))).and
      (slow_window hslow))
  obtain ⟨es,Rs,hes,hRs,hslp⟩ := Marginal.shifted_scale .d2 (by positivity : 0 < 8*b)
    (by linarith only [hb8]) hC₀ (by positivity : 0 < δ_red / 200) one_pos
  obtain ⟨ec,Rc,hec,hRc,hcon⟩ := contour_exterior .d2 hC₀ hδ_red
  let εZ := min eg (min es ec)
  have hεZ := lt_min heg (lt_min hes hec)
  refine ⟨εZ,max (max 1 (max (1 / ρo) (1 / ρg))) (max R₀ (max Rs Rc)), hεZ,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro J hJ hlarge q hq hp hwid Z hZ e hel _hconv m hm
  let R := polaronR .d2 (4 / J)
  obtain ⟨hbase,hsR₀,hcR⟩ := (show R₀ ≤ R ∧ Rs ≤ R ∧ Rc ≤ R by
    simpa only [max_le_iff] using (le_max_right _ _).trans hlarge)
  obtain ⟨aZ,haZ,hAZ,hcontour⟩ := hcon εZ hεZ.le ((show εZ ≤ ec from (min_le_right _ _).trans (min_le_right _ _))) J hJ hcR Z hZ
  have hslopes := hslp hJ (show εZ ≤ es from (min_le_right _ _).trans (min_le_left _ _)) hsR₀ Z hZ e hel m hm
  refine ⟨aZ,haZ,?_⟩
  intro ξ_tot hξ_tot
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hT, hG⟩, hRed⟩, hSpin⟩, hK⟩, hsR⟩, hWend⟩, hR_max⟩, hroot_max⟩, _⟩ :=
    h₀R R hbase
  have hR_Ro : Ro ≤ R := (le_max_left _ _).trans hR_max
  have hR_1600 : 1600 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR_max)
  have hR_1600w : 1600 * w / c₀ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR_max)
  have hR1 : 1 ≤ R := hRo.trans hR_Ro
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hmin : max (1 / ρo) (1 / ρg) ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlarge)
  have hpo : CorrectPeriod R ρo q := hp.mono hR0.le (le_max_left _ _)
    ((div_le_iff₀' hρo).mp ((le_max_left _ _).trans hmin))
  have hpg : CorrectPeriod R ρg q := hp.mono hR0.le (le_max_right _ _)
    ((div_le_iff₀' hρg).mp ((le_max_right _ _).trans hmin))
  have hs1 : 1 ≤ s n R := by exact_mod_cast hRo.trans hsR
  let W : Window := ⟨n, s n R, hn1, hs1, α, hα_pos, hα1, 1 / 16, by norm_num, by norm_num⟩
  have hbal : balanced .d2 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d2 hR0 n _
  have hsmall : S₀ ≤ (q : ℝ) / R := (le_max_left _ _).trans hwid.1
  have hwide : Cw ≤ (q : ℝ) / R := (le_max_right _ _).trans hwid.1
  have h1000 : 1000 * w ≤ (q : ℝ) / R := (hc.trans hcw).trans hwide
  have hsmax : (q : ℝ) / R ≤ S := hwid.2
  have h42 : 42 * w * R ≤ (q : ℝ) := (le_div_iff₀ hR0).mp (by linarith only [h1000,hw1])
  have hr2 : 2 ≤ root R := (le_max_left _ _).trans hroot_max
  have hrS : 2 * S ≤ root R := (le_max_right _ _).trans hroot_max
  have hgeo := noread_geometry_2D hc₀ hR_1600 hR_1600w hw1 hr2 hrS h1000 hsmax
  have hq2 : 2 ≤ q := by have := hgeo.fine_small; have := hgeo.pos_small; omega
  let l := smallCellSide2D R
  let l₁ := largeCellSide2D R c₀ w
  let x : ℝ := ξ_tot / 5
  have hx : 0 < x := by dsimp only [x]; positivity
  have hcut := hrep R hR_Ro q hq2 hpo ⟨hcw'.trans hwide, hsmax⟩ W rfl rfl hsR
    (le_of_lt hWend) (μ R) (Balanced.balancedMu_pos .d2 hR0 _ _) hbal x hx
  have hG_ev := hG hJ rfl hεZ (min_le_left _ _) Z hZ aZ haZ hAZ e hel m hm
    q hq2 hpg ⟨hcw.trans hwide, hsmax⟩ hgeo W rfl rfl rfl rfl x hx
  have hRed_ev := hRed hJ rfl hslopes.2.1 q hq2 ⟨h1000, hsmax⟩ hgeo W rfl rfl rfl rfl x hx
  have hSpin_ev := hSpin hJ rfl q hq2 ⟨h1000, hsmax⟩ hgeo W (μ R)
  filter_upwards [hT (μ R) W rfl rfl hα_th hbal q hq hsmall x hx, hG_ev, hRed_ev, hSpin_ev, hcut,
    hcontour x hx,eventually_ge_atTop (4*q),
    eventually_ge_atTop (max 20 (max (20 * (2 * l + 2)) (20 * (2 * l₁ + 2))))]
    with L hbudget hcompare hreduce hspinL hreplace hco h4 hL
  intro _ hEven D h hh u ψ v hψ h1 hv g hf
  have hu : nsq g = 1 :=
    (LocalGauge.nsq_gauged (g := v) hv.sq_one hψ.1).trans (by rw [h1,one_pow])
  obtain ⟨K, hk, hk0⟩ := hK (by linarith only [h1000,hw1]) hsmax hpo D.divides
  have hL_small : 20 * (2 * l + 2) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_large : 20 * (2 * l₁ + 2) ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨p, hp'⟩ := exists_cellParams hgeo.pos_small (by omega : 17 * l ≤ L)
  obtain ⟨p₁, hp₁'⟩ := exists_cellParams hgeo.pos_large (by omega : 17 * l₁ ≤ L)
  have : NeZero p := ⟨by have := hp'.m_pos; omega⟩
  have : NeZero p₁ := ⟨by have := hp₁'.m_pos; omega⟩
  obtain ⟨X, hcubes, hexact, hσ⟩ := hspinL hEven D K hk hk0 p p₁ hp' hp₁' u g hf hu
  have hred_all := hreduce hEven D K hk hk0 p p₁ hp' hp₁' u g hf hu X hcubes hexact
  let β := betaNoRead2DC p l q K τ η (Outside.nonVoidZone .d2 L q u) g
  let Dp := D_pos_physC p₁ l₁ q W R g
  have hD_nn : ∀ a, 0 ≤ Dp a := fun a => D_pos_physC_nonneg p₁ l₁ q W R g a
  let psite := pressure e (cutoff .d2 J (8 * b)) m
  let π_I : Radii M → Law (Region .d2 L) :=
    fun r => law hq2 p l (outerRegion .d2 L q u r.1)
  let lhs := fun r : Radii M => (π_I r).mean (fun I => surfaceZ Z aZ R m I v ψ)
  let rhs := fun r : Radii M => planarNet D J R m δ_red x M u g (π_I r)
  let target := localGrandZ Z aZ R m Finset.univ v ψ
  have hRq : R ≤ (q:ℝ) := by
    simpa using (le_div_iff₀ hR0).mp (show 1 ≤ (q:ℝ)/R by linarith only [h1000,hw1])
  have htZ : max 1 Z.range ≤ q := by
    have hlen : (Z.range:ℝ) ≤ R := hZ.1.trans
      (Real.sqrt_le_iff.mpr ⟨hR0.le, by nlinarith only [hR1]⟩)
    exact max_le (by omega) (Nat.cast_le.mp (hlen.trans hRq))
  let Y : Flex.Ensemble .d2 L := ⟨X.n,X.ν,X.raw,X.cut τ⟩
  have hrg (r : Radii M) :
      ∃ z, ZCase.RadiusCollarInput2D D W (fun _ => K) J b m psite (μ R) η 10 C₁ C₂ Cw
        (C_red1 + 1) C_red2 C_red3 c_D δ_red (δ_red / 4) x (2*x) x M r.1 u g β Dp
        X.ν (X.cut τ) (π_I r) z (lhs r) (rhs r) target := by
    obtain ⟨hr, hr'⟩ := Finset.mem_Icc.mp r.2
    have hrM : r.1 + 10 ≤ M := by omega
    let O := outerRegion .d2 L q u r.1
    have hsurf : SurfaceLaw .d2 R w 10 q O (π_I r) :=
      shape D hp' hgeo.fine_small hgeo.surface u r.1
    have hloc := fun I (hi : 0 < (π_I r).weight I) =>
      snapped_loc hp' hgeo.fine_small (Nat.le_of_dvd (NeZero.pos L) D.divides) hi
    have hgl := hcompare hEven D K hk hk0 p p₁ hp' hp₁' h hh u ψ v hψ h1 hv hf r.1 hr hrM
    have hco' := hco hEven q hq2 hRq h4 D b m u ψ hψ.1 h1
      (fock_fits D hψ.1 hv hf) v hv (π_I r) (rim_cover D hq2 hp' hgeo.fine_small (by omega) Z htZ u)
    have hnet := net_valid D (π_I r) hv hJ hR0 hδ_red hu (fun I hi => (hloc I hi).2) hrM hco'
    have hg : IsGridUnion (cornerTorusGrid .d2 L q) O :=
      cornerTorusGrid_isGridUnion .d2 D.divides (show outerCorners .d2 L q u r.1 ⊆
        corners .d2 L q from Finset.filter_subset _ _)
    have hrep' := hreplace hEven D.divides K hk hk0 p hp' hgeo.fine_small _ hg hsurf
    exact hjoin D K W (π_I r) Y β Dp hJ rfl hR0 hw1 h42 hb.le hη.le hηb (min_le_right _ _)
      (by linarith only [ha'] : 0 ≤ a') (by linarith only [hc',hw1] : 0 ≤ c')
      (by linarith only [hc,hcw,hw1] : 0 ≤ Cw) (by positivity)
      h₁ ((le_max_left _ _).trans hd) (le_max_right _ _)
      ((le_max_right _ _).trans hd) hr hrM hf hu hD_nn hσ hsurf (fun I hi => (hloc I hi).1)
      (hred_all r.1 hr hrM) hgl hnet (fun i => hrep' _)
  choose z hz using hrg
  have h' := ZCase.threshold_two D K hR0 hσ
  refine ⟨X.n, W, μ R, fun _ => K, fun y => Period.budget y K W (μ R) η H_T c_cell q,
    β, Dp, X.ν, X.raw, X.cut τ, π_I, z, lhs, rhs, δ_red / 4, x, 2*x, x, x,
    hD_nn, by nlinarith only [sq_nonneg δ_red], hx.le, hx.le, by unfold x; exact le_of_eq (by ring),
    hbudget K D hk0 C₂ hthr (Fin X.n), ?_, hz⟩
  exact ⟨h'.beta_nonneg,h'.raw_fits,h'.mean_occ_le,h'.trunc_le_raw,
    fun a ha hk => (h'.outside_le a ha hk).trans (min_le_left _ _),h'.beta_le⟩

/-- Both hypotheses are explicit until their proofs are supplied. -/
theorem planar_leaf {α c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 100)
    (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (hbody : PositiveGain α)
    (hsurf : ∀ C₀ : ℝ, 0 ≤ C₀ → SurfaceLower α c₀ C₀) : LeafLawZ .d2 := by
  apply ZCase.planar_leaf_of_section
  intro C₀ hc
  exact package hc₀ hc hα hα_lt
    (reduction2DEstimate2D_of_theorem_3_1 hc₀ hc₀' hα hα_lt hbody) (hsurf C₀ hc)

end SquareTJ.PlanarZ
