-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideTile
public import FixedU.WideSigns
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
namespace Marginal.WideCost

open SquareTJ.PlanarZ
lemma shift_D {L p l q : ℕ} [NeZero L] [NeZero p] (hp : CellParams L p l) (hl : 2*l ≤ L)
    (hd : q ∣ L) (W : Window) (R : ℝ) (f : CWave .d2 L) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun a =>
      D_pos_physC p l q W R (translateWaveC a f) Q / ((q:ℝ)/R)^2) = nuD2DC p l q W R f := by
  unfold nuD2DC
  simp only [div_eq_inv_mul,Law.mean_scale]
  apply congrArg
  symm
  unfold Law.mean
  refine (Equiv.sum_comp (Equiv.addRight Q) (fun a : Sites .d2 L =>
    (Outside.unifSiteLaw .d2 L).weight a *
      D_pos_physC p l q W R (translateWaveC a f) 0)).symm.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  change (Outside.unifSiteLaw .d2 L).weight (a + Q) *
      D_pos_physC p l q W R (translateWaveC (a + Q) f) 0 = _
  have hw : (Outside.unifSiteLaw .d2 L).weight (a + Q) = (Outside.unifSiteLaw .d2 L).weight a := rfl
  rw [hw]
  refine congrArg (_ * ·) ?_
  obtain ⟨s, hs, htw⟩ := translateWaveC_add_eq_smul a Q f
  rw [htw, D_pos_physC_smul W R hs]
  exact D_pos_physC_translateWaveC hp hl hd W R (translateWaveC a f) hQ

theorem shift_labels {L p l q : ℕ} [NeZero L] [NeZero p] {R w : ℝ}
    (hp : CellParams L p l) (hl : 2*l ≤ L) (hq : 0 < q) (hd : q ∣ L)
    (K : Cells .d2 L R w) (hk : K.k ∣ q) (ho : K.offset = 0) (hr : 0 < R) (_hw : 0 < w) (W : Window)
    (τ η : ℝ) (f : CWave .d2 L) {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    let π := Outside.unifSiteLaw .d2 L
    let s := (q:ℝ)/R
    π.mean (fun a => betaNoRead2DC p l q K τ η Finset.univ (translateWaveC a f) Q) ≤
        9 * s^2 * nuBad2DC p l q K τ η f ∧
    π.mean (fun a => vEmptyNoRead2DC p l q K τ η Finset.univ (translateWaveC a f) Q) ≤
        9 * s^2 * nuEmpty2DC p l q K τ η f := by
  intro π s
  have hc : ((Outside.enlargedCorners .d2 L q 1 Q).card:ℝ) ≤ 9 := by
    exact_mod_cast (show (Outside.enlargedCorners .d2 L q 1 Q).card ≤ 9 from
       Outside.enlargedCorners_card_le hq hd 1 hQ)
  obtain ⟨he,hb,_⟩ := signs (p := p) (p₁ := p) (l := l) (l₁ := l) (q := q) K
    W τ η 0 f f
  unfold π
  rw [← tile_Bad hr hq hp hl hd K hk ho τ η f Q,← tile_Empty hr hq hp hl hd K hk ho τ η f Q]
  have h := mul_le_mul_of_nonneg_right hc (sq_nonneg s)
  exact ⟨(mul_le_mul_of_nonneg_left h hb).trans_eq (mul_comm _ _),
    (mul_le_mul_of_nonneg_left h he).trans_eq (mul_comm _ _)⟩
end Marginal.WideCost

end FixedU
