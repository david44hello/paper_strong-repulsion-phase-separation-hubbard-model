-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import FixedU.NetExterior
public import FixedU.CubicLeaf
public import WeakExchange.GridPrice
public import WeakExchange.ExteriorPeriods
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators
open Exterior Filter Topology FixedU FixedU.Marginal.Reference
open CrudeApply (pathConst)

private lemma aperture :
    ∃ ς : ℝ, 0 < ς ∧ ς < 1 ∧ pathConst .d3 * ς ≤ 1/2 ∧
      ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4 := by
  have hc := CrudeApply.three_le_pathConst .d3
  have hp : 0 < pathConst .d3 := by linarith
  refine ⟨min (1/10000) ((1/2)/pathConst .d3),by positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_,?_⟩
  · exact (le_div_iff₀' hp).mp (min_le_right _ _)
  · norm_num [Dim.toNat]
    linarith only [min_le_left ((1:ℝ)/10000) ((1/2)/pathConst .d3)]

variable {w : ℝ}
lemma physical_lengths (hw : 24 ≤ w) :
    ∀ᶠ R : ℝ in atTop, w^2 ≤ (Exterior.side R:ℝ) ∧ (2*(Exterior.side R:ℝ)+6)*w ≤ R := by
  have hw' : 0 < w := by linarith
  filter_upwards [eventually_ge_atTop (0:ℝ), Exterior.root_grows.eventually_ge_atTop (w^2)]
    with R hr ht
  let t := Exterior.root R
  have ht1 : 1 ≤ t := by unfold t; nlinarith
  have h1 : 1 ≤ t^9 := one_le_pow₀ ht1
  obtain ⟨hlo,hhi⟩ := Exterior.ceil_bounds ht1 9
  change (Exterior.side R:ℝ) ≤ 2*t^9 at hhi
  have ht9 : t ≤ t^9 := by simpa using Exterior.power_drop ht1 (by decide : 1 ≤ 9)
  refine ⟨ht.trans (ht9.trans hlo),?_⟩
  have ht10 : 10*w ≤ t := by unfold t; nlinarith
  calc
    _ ≤ 10*t^9*w := mul_le_mul_of_nonneg_right (by linarith only [hhi,h1]) hw'.le
    _ = t^9*(10*w) := by ring
    _ ≤ t^9*t := mul_le_mul_of_nonneg_left ht10 (by linarith)
    _ = t^10 := by ring
    _ ≤ t^20 := Exterior.power_drop ht1 (by decide)
    _ = R := Exterior.root_pow hr
set_option maxHeartbeats 1200000 in
/-- Construct a common choice of constants, measured labels and
one-body replacements for the perturbed three-dimensional leaf. -/
theorem packageZ {α : ℝ} {T : Balanced.ScaleTest} (hα : 1 - thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : ScheduledEstimate α T) (hone : GridReplacement α)
    {C₀ : ℝ} (hc₀ : 0 ≤ C₀) : Nonempty (ZCase.Section45Z C₀) := by
  have ha2 : 1/2 ≤ α := by norm_num [thetaVal] at hα; linarith
  obtain ⟨H,cT,b₀,cp,_,hcT,hb₀,hb₈,hcp,s,hs,hbud⟩ := torus_cube_budgets_with .d3 T
  obtain ⟨Cred,hCred,hsupply⟩ := supply_eventually
  obtain ⟨B',C',_,_,hjoin⟩ := join_budget
  obtain ⟨CII,hII,hshift⟩ := hfixed
  obtain ⟨C,hC,hcmp⟩ := cubic hc₀
  obtain ⟨B,D₀,hB,hD,hpay⟩ := to_payment
  obtain ⟨ς,hς,hς',hpath,hshell⟩ := aperture
  let Hm := (1:ℝ)
  have hHm : 1 ≤ Hm := le_rfl
  obtain ⟨Ho,_,hind⟩ := hone
  let H₀ := max (max Hm Ho) ((3:ℝ)^Dim.d3.toNat * H)
  have hH₀ : 1 ≤ H₀ := hHm.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨⟨b₀/2,cT,cp,10,H₀,1,redVolume Cred+1,redBoundary Cred,
    by positivity,by linarith only [hb₈],hcT,hcp,by norm_num,hH₀,zero_le_one,?_,?_,?_⟩⟩
  · have := Sec1.kappaConst_pos .d3
    unfold redVolume
    positivity
  · unfold redBoundary
    positivity
  intro C₂ hC₂
  have hC₂p : 0 < C₂ := zero_lt_one.trans_le (hH₀.trans hC₂)
  have hthr : (3:ℝ)^Dim.d3.toNat*H ≤ C₂ := (le_max_right _ _).trans hC₂
  let A := firstConstant C C₀ C₂ ς
  have hA : 24 ≤ A := le_max_left _ _
  let a := (A+1)*(1+(B+16))
  have ha24 : 24 ≤ a := by unfold a; nlinarith only [hA,hB]
  have ha : 1 ≤ a := by linarith only [ha24]
  obtain ⟨a',ha',hoa⟩ := hind C₂ ((le_max_right Hm Ho).trans ((le_max_left _ _).trans hC₂))
  let C₁ := max (max a a') (a'*(1+B'))
  have h₁ : a ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have h₁' : a' ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₁,ha.trans h₁,?_⟩
  intro b hb hb' w hw
  have hb8 : b < 1/8 := by linarith only [hb₈,hb']
  have hw1 := (ha.trans h₁).trans hw
  have hw0 := zero_lt_one.trans_le hw1
  obtain ⟨ηT,hηT,hbt⟩ := hbud b hb (by linarith only [hb₀,hb'])
  have hw24 := ha24.trans (h₁.trans hw)
  let ζ := (1/100)/w
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hζw : ζ*w ≤ 1/100 := (div_mul_cancel₀ _ hw0.ne').le
  let ρg := ς*ζ
  have hρg : 0 < ρg := mul_pos hς hζ
  have hρg' : ρg ≤ 1/2 := (mul_le_of_le_one_left hζ.le hς'.le).trans
    (by unfold ζ; rw [div_le_iff₀ hw0]; linarith only [hw24])
  obtain ⟨ηg,hηg,hgt⟩ := hcmp hb hb8 hw24 hς hς' hpath hshell hζ hζw
  obtain ⟨ρ,ηo,hρ,hρ',hηo,hot⟩ := hoa w (h₁'.trans hw)
  refine ⟨max ρ ρg,min (min ηT ηg) (min ηo (b/2)),lt_max_of_lt_left hρ,
    max_le hρ' hρg',by positivity,?_⟩
  intro η hη he
  obtain ⟨h₀,h₀'⟩ := le_min_iff.mp he
  obtain ⟨cc,S₀,hcc,hS₀,hbt'⟩ := hbt η w hη (le_min_iff.mp h₀).1 hw1
  obtain ⟨cg,eg,tg,hcg,heg,htg,hgc⟩ := hgt hC₂p.le hη (le_min_iff.mp h₀).2
  let c := max cg ((A+1)*D₀*3^Dim.d3.toNat+badConstant C₀ ς ζ w η)
  have hc := hcg.trans (le_max_left cg _ : cg ≤ c)
  obtain ⟨c',hc',hoc⟩ := hot η hη (le_min_iff.mp h₀').1
  have hηb : 2*η ≤ b := by linarith only [(le_min_iff.mp h₀').2]
  let Cw := max (max c c') (2 * max (c) (a'*C'*3^Dim.d3.toNat+c'))
  have hcw : c ≤ Cw := (le_max_left _ _).trans (le_max_left _ _)
  have hcw' : c' ≤ Cw := (le_max_right _ _).trans (le_max_left _ _)
  have hdprice : max c (a'*C'*3^Dim.d3.toNat+c') ≤ Cw/2 :=
    (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (le_max_right _ _)
  refine ⟨Cw,cc,S₀,hc.trans hcw,hcc,hS₀,?_⟩
  intro M hM S hS δ δ₁ δ₂ hδ hd1 hδ₁ hδ₂
  have _hcS := hcw.trans ((le_max_right _ _).trans hS)
  have hcS' := hcw'.trans ((le_max_right _ _).trans hS)
  obtain ⟨ε,hε,hε1,hsl⟩ := choose_slack Cred hII hδ
  obtain ⟨δ',hd,hde,n,hn,hfixN⟩ := hshift ε hε
  let τ := min tg ε
  have hτ := lt_min htg hε
  have hte : τ ≤ ε := min_le_right _ _
  have hclean := hgc hτ (min_le_left _ _)
  obtain ⟨es,Rs,hes,hRs,hslp⟩ := Marginal.shifted_scale .d3 (by positivity : 0 < 8*b)
    (by linarith only [hb8]) hc₀ (half_pos hd) one_pos
  obtain ⟨ec,Rc,hec,hRc,hcon⟩ := contour_exterior .d3 hc₀ hδ
  let εZ := min eg (min es ec)
  have hεZ : 0 < εZ := lt_min heg (lt_min hes hec)
  obtain ⟨Ro,hRo,hrep⟩ := hoc S hcS' (δ/4) (by positivity)
  obtain ⟨hpass,hslow,hs_top,hstop,hpow,hμ,_⟩ := hs n hn
  let μ := fun R => Balanced.balancedMu .d3 R n (s n R)
  have hsupp := hsupply (S := S) hb hb8 hw1 hC₂p.le hII hη hδ (by linarith only [hd1]) hd
    (hde.trans hε1) hτ (hsl δ' τ hd hde hτ hte) (lt_min hδ₁ hb) hδ₂ hslow hstop hμ
  have hRo0 := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R:ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  obtain ⟨R₀,h₀R⟩ := eventually_atTop.1
    ((((((((hsupp.and (hbt' n hn)).and hclean).and (hfixN _ hpass hslow hs_top hstop hpow)).and
      (aligned_eventually hw0 hρ S)).and hsen).and
        (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0)))).and (eventually_ge_atTop Ro)).and
        (physical_lengths hw24))
  refine ⟨εZ,max (max 1 (max (1/ρ) (1/ρg))) (max R₀ (max Rs Rc)),hεZ,
    (le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro J hJ hlarge q hq hp hwid Z hZ e hel _hconv m hm
  let R := polaronR .d3 (4/J)
  obtain ⟨hbase,hsR₀,hcR⟩ := (show R₀ ≤ R ∧ Rs ≤ R ∧ Rc ≤ R by
    simpa only [max_le_iff] using (le_max_right _ _).trans hlarge)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hE,hT⟩,hG⟩,hF⟩,hK⟩,hsR⟩,hWend⟩,hR⟩,hl,hl'⟩ := h₀R R hbase
  have hεs : εZ ≤ es := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : εZ ≤ ec := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨aZ,haZ,hAZ,hcontour⟩ := hcon εZ hεZ.le hεc J hJ hcR Z hZ
  have hslopes := hslp hJ hεs hsR₀ Z hZ e hel m hm
  refine ⟨aZ,haZ,?_⟩
  intro ξ hξ
  have hR0 := hRo0.trans_le hR
  have hmin : max (1/ρ) (1/ρg) ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlarge)
  have hpo := hp.mono hR0.le (le_max_left _ _)
    ((div_le_iff₀' hρ).mp ((le_max_left _ _).trans hmin))
  have hpg := hp.mono hR0.le (le_max_right _ _)
    ((div_le_iff₀' hρg).mp ((le_max_right _ _).trans hmin))
  have hs1 : 1 ≤ s n R := by exact_mod_cast hRo.trans hsR
  let W : Window := ⟨n,s n R,hn,hs1,α,by linarith only [ha2],hα1,1/16,by norm_num,by norm_num⟩
  have hbal : balanced .d3 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d3 hR0 n _
  have hsmall : S₀ ≤ (q:ℝ)/R := (le_max_left _ _).trans hwid.1
  have hwide : Cw ≤ (q:ℝ)/R := (le_max_right _ _).trans hwid.1
  have h1000 := (hc.trans hcw).trans hwide
  have hsmax : (q:ℝ)/R ≤ S := hwid.2
  have hRq : R ≤ (q:ℝ) := by
    simpa using (le_div_iff₀ hR0).mp (show 1 ≤ (q:ℝ)/R by linarith only [h1000,hw1])
  have h42 : 42*w*R ≤ (q:ℝ) := (le_div_iff₀ hR0).mp (by linarith only [h1000,hw1])
  obtain ⟨hq2,hN,hdata⟩ := hE hJ rfl hslopes.2.1 W rfl rfl ha2 h1000 hsmax
  obtain ⟨hgeo,hsup⟩ := hdata
  let x := ξ/5
  have hx : 0 < x := by unfold x; positivity
  have hcut := hrep R hR q hq2 hpo ⟨hcw'.trans hwide,hsmax⟩ W rfl rfl hsR
    (le_of_lt hWend) (μ R) (Balanced.balancedMu_pos .d3 hR0 _ _) hbal x hx
  have hcompare := hG hJ rfl hεZ.le (min_le_left _ _) Z hZ aZ haZ hAZ e hel m hm q hq2
    ((le_max_left _ _).trans (hcw.trans hwide)) hpg hl hl' hgeo x hx
  filter_upwards [hT (μ R) W rfl rfl hα hbal q hq hsmall x hx, hsup x hx,
    hF W rfl rfl rfl rfl q hRq, hcompare, hcut, hcontour x hx,
    reference_states hJ haZ hel hslopes.1 hm hx, eventually_ge_atTop (4*q),
    eventually_gt_atTop (2*Z.range)]
    with L hbudget hsample hfx hcmpL hreplace hco hminL h4 hZL
  intro _ hEven D h hh u φ v hφ h1 hv g hf R'
  have hu : nsq g = 1 :=
    (LocalGauge.nsq_gauged (g := v) hv.sq_one hφ.1).trans (by rw [h1,one_pow])
  obtain ⟨K,hk,hk0⟩ := hK (by linarith only [h1000,hw1]) hsmax hpo D.divides
  obtain ⟨p,hp',hall⟩ := hsample D (fun [inst : Mesh] => hfx hEven D.divides) M
  obtain ⟨X,hσ,hradius⟩ := hall K u g hf hu
  let π := fun r : Radii M => law hq2 p (Exterior.side R) (outerRegion .d3 L q u r.1)
  let β := avgBeta (validCellParams_iff_cellParams.mpr hp') K q τ η u g
  let psite := pressure e (cutoff .d3 J (8*b)) m
  let lhs := fun r : Radii M => (π r).mean (fun I => surfaceZ Z aZ R m I v φ)
  let rhs := fun r : Radii M => net D J R m δ x M u g (π r)
  let target := localGrandZ Z aZ R m Finset.univ v φ
  have htZ : max 1 Z.range ≤ q := by
    have hlen : (Z.range:ℝ) ≤ R := hZ.1.trans
      (Real.sqrt_le_iff.mpr ⟨hR0.le, by nlinarith only [hRo.trans hR]⟩)
    exact max_le (by omega) (Nat.cast_le.mp (hlen.trans hRq))
  obtain ⟨pL,hpL,_,_,_,_,hminimum⟩ := hminL hEven
  have hfloor : (-(psite/J) - x) * vol .d3 R (Finset.univ : Region .d3 L) ≤
      surfaceZ Z aZ R m Finset.univ v φ := by
    refine le_trans ?_ ((hminimum v hv).1.2 ⟨φ,⟨hφ.1,h1⟩,rfl⟩)
    refine mul_le_mul_of_nonneg_right ?_ (GlueAverage.volume_pos .d3 L hR0).le
    change |pL - psite/J| ≤ x at hpL
    linarith only [(abs_le.mp hpL).2]
  have hrg (r : Radii M) :
      ∃ z, ZCase.RadiusCollarInput D W (fun _ => K) J b m psite (μ R) η 10 C₁ C₂ Cw
        (redVolume Cred + 1) (redBoundary Cred) δ (δ/4) x (2*x) x M r.1 u g β X.ν (X.cut)
        (π r) z (lhs r) (rhs r) target := by
    obtain ⟨hr,hr'⟩ := Finset.mem_Icc.mp r.2
    have hrM : r.1+10 ≤ M := by omega
    obtain ⟨hsurf,hlocal,hred⟩ := hradius r.1 hr hrM
    have hgl := hpay (C := C) (C₀ := C₀) (C₂ := C₂) (ς := ς) (ζ := ζ)
      (a := a) (c := c) hq2 D K hp' hτ hJ rfl hR0 hw1 h42 rfl hgeo.fine hk hk0
      hb.le hη.le hηb hr hrM le_rfl (le_max_right _ _) hZ hZL hEven hh hφ h1 hv hf
      hx hfloor (hcmpL hEven D.divides)
    have hco' := hco hEven q hq2 hRq h4 D b m u φ hφ.1 h1
      (fock_fits D hφ.1 hv hf) v hv (π r) (rim_cover D hq2 hp' hgeo.fine (by omega) Z htZ u)
    have hnet := net_valid D (π r) hv hJ hR0 hδ hu
      (fun I hi => (snapped_loc hp' hgeo.fine (Nat.le_of_dvd (NeZero.pos L) D.divides) hi).2)
      hrM hco'
    have hg : IsGridUnion (cornerTorusGrid .d3 L q) (outerRegion .d3 L q u r.1) :=
      cornerTorusGrid_isGridUnion .d3 D.divides (show outerCorners .d3 L q u r.1 ⊆
        corners .d3 L q from Finset.filter_subset _ _)
    have hrep' := hreplace hEven D.divides K hk hk0 p hp' hgeo.fine _ hg hsurf
    exact hjoin D K W (π r) X β hJ rfl hR0 hw1 h42 hb.le hη.le hηb (min_le_right _ _)
      (by linarith only [ha'] : 0 ≤ a') (by linarith only [hc',hw1] : 0 ≤ c') (by linarith only [hc,hcw,hw1] : 0 ≤ Cw) (by positivity)
      h₁ ((le_max_left _ _).trans hdprice) (le_max_right _ _)
      ((le_max_right _ _).trans hdprice) hr hrM hf hu hσ hsurf hlocal hred hgl hnet (fun i => hrep' _)
  choose z hz using hrg
  refine ⟨X.n,W,μ R,fun _ => K,(fun y => Period.budget y K W (μ R) η H cc q),β,X.ν,X.raw,X.cut,π,z,
    lhs,rhs,δ/4,x,2*x,x,x,by nlinarith only [sq_nonneg δ],hx.le,hx.le,
    by unfold x; exact le_of_eq (by ring),?_,FixedU.Marginal.Reference.relax_loss D K hR0 hσ,hz⟩
  exact hbudget K D hk0 C₂ hthr (Fin X.n)

theorem cubic_leaf : LeafLawZ .d3 := by
  apply ZCase.leaf_of_section
  intro C₀ hc
  obtain ⟨T,ht⟩ := schedule_of_ratio fixed_at_ratio
  exact packageZ (by norm_num [thetaVal,HubbardTexture.alpha0])
    (by norm_num [HubbardTexture.alpha0]) ht (TruncatedPair.grid_replacement _) hc

end WeakExchange.Flex
