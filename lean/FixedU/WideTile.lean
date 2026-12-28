-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WideInputs
public import FixedU.PlanarCov
public import FixedU.RefTiling
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open SquareTJ.Wide.SingleLocal SquareTJ.PlanarZ
namespace Marginal.WideCost

variable {L p p₁ q l l₁ kc : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f g : CWave .d2 L} {Q : Sites .d2 L}

open MeasureTheory HubbardDoping.Body HubbardDoping.Spin SquareTJ.NoReadLaw2D
open scoped ComplexOrder

lemma local_tile (K : Cells .d2 L R w) (hk : K.k ∣ q) (ho : K.offset = 0)
    (hd : q ∣ L) (Q : Sites .d2 L) (u : Sites .d2 L → ℝ) :
    (∑ t ∈ Outside.enlargedCorners .d2 L q 1 Q, ∑ a ∈ K.inside (cube q t), u a) =
    ∑ a ∈ K.inside (enlarged .d2 L q Q), u a := by
  let X := Outside.enlargedCorners .d2 L q 1 Q
  have he : X.biUnion (cube q) = enlarged .d2 L q Q := Outside.enlargedRegion_one_eq Q
  have hsub (x) (hx : x ∈ X) := (Finset.mem_filter.mp hx).1
  have hh (y) (_hy : y ∈ K.origins) : y ∈ K.box y := Whitney.self_mem_cube K.pos y
  have hdis : (X : Set (Sites .d2 L)).PairwiseDisjoint (fun t => K.inside (cube q t)) := by
    intro t ht t' ht' hne
    change Disjoint (K.inside (cube q t)) (K.inside (cube q t'))
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨hmem,h₁⟩ := Finset.mem_filter.mp hy
    have h₂ := (Finset.mem_filter.mp hy').2
    exact hne ((Whitney.eq_cornerOf_of_mem_cube hd (hsub t ht) (h₁ (hh y hmem))).trans
      (Whitney.eq_cornerOf_of_mem_cube hd (hsub t' ht') (h₂ (hh y hmem))).symm)
  rw [← Finset.sum_biUnion hdis,← he]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext y
  rw [Cells.inside,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨t,ht,hy⟩
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hy
    exact ⟨hm,hb.trans (Finset.subset_biUnion_of_mem (cube q) ht)⟩
  · rintro ⟨hm,hb⟩
    obtain ⟨t,ht,hy⟩ := Finset.mem_biUnion.mp (hb (hh y hm))
    exact ⟨t,ht,Finset.mem_filter.mpr ⟨hm,RefCells.box_subset_cube_of_meets K hk ho hd hm (hsub t ht)
      ⟨y,Finset.mem_inter.mpr ⟨hh y hm,hy⟩⟩⟩⟩

lemma tile_Empty {R w : ℝ} {p l q : ℕ} [NeZero p]
    (hR : 0 < R) (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (τ η : ℝ) (Φ : CWave .d2 L) (z : Sites .d2 L) :
    nuEmpty2DC p l q K τ η Φ * (((Outside.enlargedCorners .d2 L q 1 z).card:ℝ)*((q:ℝ)/R)^2) =
      (Outside.unifSiteLaw .d2 L).mean (fun a => vEmptyNoRead2DC p l q K τ η Finset.univ (translateWaveC a Φ) z) := by
  unfold vEmptyNoRead2DC
  have hs1 : (0 : ℝ) < ((q : ℝ) / R) ^ 2 := by positivity
  unfold nuEmpty2DC
  have hlhs : ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (translateWaveC a Φ) ω) (cube q 0)) / ((q : ℝ) / R) ^ 2) *
      (((Outside.enlargedCorners .d2 L q 1 z).card : ℝ) * ((q : ℝ) / R) ^ 2) =
      ∑ Q ∈ Outside.enlargedCorners .d2 L q 1 z,
        (Outside.unifSiteLaw .d2 L).mean fun a =>
          partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
            Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
              (partRawPair P (translateWaveC a Φ) ω) (cube q 0)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold Law.mean
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [hs1.ne']
  rw [hlhs]
  have hQ_eq : ∀ Q ∈ Outside.enlargedCorners .d2 L q 1 z,
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (translateWaveC a Φ) ω) (cube q 0))) =
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (translateWaveC a Φ) ω) (cube q Q))) := by
    intro Q hmem
    have hQ := (Finset.mem_filter.mp hmem).1
    unfold Law.mean
    refine (Equiv.sum_comp (Equiv.addRight Q) (fun a : Sites .d2 L =>
      (Outside.unifSiteLaw .d2 L).weight a *
        partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (translateWaveC a Φ) ω) (cube q 0)))).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Outside.unifSiteLaw .d2 L).weight (a + Q) *
        partSingleMean2DC p l (translateWaveC (a + Q) Φ) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P ((translateWaveC (a + Q) Φ)) ω) (cube q 0)) = _
    have hw : (Outside.unifSiteLaw .d2 L).weight (a + Q) = (Outside.unifSiteLaw .d2 L).weight a := rfl
    rw [hw]
    refine congrArg (_ * ·) ?_
    obtain ⟨s, hs, htw⟩ := translateWaveC_add_eq_smul a Q Φ
    rw [htw]
    have hsm : partSingleMean2DC p l (fun η => (s:ℂ) * translateWaveC Q (translateWaveC a Φ) η) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P ((fun η => (s:ℂ) * translateWaveC Q (translateWaveC a Φ) η)) ω) (cube q 0)) =
        partSingleMean2DC p l (translateWaveC Q (translateWaveC a Φ)) (fun P ω =>
          Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P ((translateWaveC Q (translateWaveC a Φ))) ω) (cube q 0)) := by
      unfold partSingleMean2DC Law.mean
      refine Finset.sum_congr rfl fun P _ => congrArg _ <|
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by
          dsimp only; rw [partSpinLabelWeight_smul P hs, partRawPair_smul P hs])
    rw [hsm]
    exact (partSingleMean2D_untrunc_shift_corner hp h2l hL K hkq hk0 τ η (translateWaveC a Φ) hQ).1
  rw [Finset.sum_congr rfl hQ_eq]
  unfold Law.mean partSingleMean2DC
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  unfold Law.mean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  have hint : ∀ Q ∈ Outside.enlargedCorners .d2 L q 1 z, Integrable (fun ω =>
      partSpinLabelWeight P (translateWaveC a Φ) ω *
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (translateWaveC a Φ) ω) (cube q Q))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun Q _ => by
    refine integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P (translateWaveC a Φ) ω *
        Outside.untruncEmptyVolume K (2 * η) Ω₀
          (partRawPair P (translateWaveC a Φ) ω) (cube q Q)) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P (translateWaveC a Φ)
      (measurable_part_badCharge_and_empty K η P Ω₀ (cube q Q) (translateWaveC a Φ)).2.2.1
      (M := vol .d2 R (Finset.univ : Region .d2 L)) fun ω => ?_
    classical
    rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
      split_ifs
      · unfold vol; positivity
      · exact le_rfl)]
    unfold Outside.untruncEmptyVolume
    have hle : ∑ z ∈ K.inside (cube q Q),
        (if Outside.untruncEmpty R (2 * η) Ω₀ (partRawPair P (translateWaveC a Φ) ω) (K.large z)
         then vol .d2 R (K.box z) else 0) ≤
        ∑ z ∈ K.origins, vol .d2 R (K.box z) := by
      refine (Finset.sum_le_sum fun z _ => by
        split_ifs
        · exact le_rfl
        · unfold vol; positivity).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by unfold vol; positivity)
    refine hle.trans (le_of_eq ?_)
    have hdisj : (K.origins : Set (Sites .d2 L)).PairwiseDisjoint K.box := by
      intro c₁ hc₁ c₂ hc₂ hne
      change Disjoint (K.box c₁) (K.box c₂)
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases Finset.mem_image.mp hc₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨z₂, hz₂, rfl⟩
      have h1 : x - K.offset ∈ cube K.k z₁ := by
        simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ ⊢
        intro j; convert hx₁ j using 2; simp only [Pi.sub_apply, Pi.add_apply]; ring
      have h2 : x - K.offset ∈ cube K.k z₂ := by
        simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂ ⊢
        intro j; convert hx₂ j using 2; simp only [Pi.sub_apply, Pi.add_apply]; ring
      exact hne (by rw [(Whitney.eq_cornerOf_of_mem_cube K.divides hz₁ h1).trans
        (Whitney.eq_cornerOf_of_mem_cube K.divides hz₂ h2).symm])
    unfold vol
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdisj, GluePrice.cells_origins_biUnion_box]
  change (∑ Q ∈ Outside.enlargedCorners .d2 L q 1 z, ∫ ω, partSpinLabelWeight P (translateWaveC a Φ) ω *
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (translateWaveC a Φ) ω) (cube q Q)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = _
  rw [← MeasureTheory.integral_finsetSum _ hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  unfold Outside.untruncEmptyVolume
  exact congrArg (_ * ·) (local_tile K hkq hk0 hL z _)

lemma tile_Bad {R w : ℝ} {p l q : ℕ} [NeZero p]
    (hR : 0 < R) (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (τ η : ℝ) (Φ : CWave .d2 L) (z : Sites .d2 L) :
    nuBad2DC p l q K τ η Φ * (((Outside.enlargedCorners .d2 L q 1 z).card:ℝ)*((q:ℝ)/R)^2) =
      (Outside.unifSiteLaw .d2 L).mean (fun a => betaNoRead2DC p l q K τ η Finset.univ (translateWaveC a Φ) z) := by
  unfold betaNoRead2DC
  have hs1 : (0 : ℝ) < ((q : ℝ) / R) ^ 2 := by positivity
  unfold nuBad2DC
  have hlhs : ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (translateWaveC a Φ) ω) (cube q 0)) / ((q : ℝ) / R) ^ 2) *
      (((Outside.enlargedCorners .d2 L q 1 z).card : ℝ) * ((q : ℝ) / R) ^ 2) =
      ∑ Q ∈ Outside.enlargedCorners .d2 L q 1 z,
        (Outside.unifSiteLaw .d2 L).mean fun a =>
          partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
            Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
              (partRawPair P (translateWaveC a Φ) ω) (cube q 0)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold Law.mean
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [hs1.ne']
  rw [hlhs]
  have hQ_eq : ∀ Q ∈ Outside.enlargedCorners .d2 L q 1 z,
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (translateWaveC a Φ) ω) (cube q 0))) =
      ((Outside.unifSiteLaw .d2 L).mean fun a =>
        partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (translateWaveC a Φ) ω) (cube q Q))) := by
    intro Q hmem
    have hQ := (Finset.mem_filter.mp hmem).1
    unfold Law.mean
    refine (Equiv.sum_comp (Equiv.addRight Q) (fun a : Sites .d2 L =>
      (Outside.unifSiteLaw .d2 L).weight a *
        partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P (translateWaveC a Φ) ω) (cube q 0)))).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Outside.unifSiteLaw .d2 L).weight (a + Q) *
        partSingleMean2DC p l (translateWaveC (a + Q) Φ) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P ((translateWaveC (a + Q) Φ)) ω) (cube q 0)) = _
    have hw : (Outside.unifSiteLaw .d2 L).weight (a + Q) = (Outside.unifSiteLaw .d2 L).weight a := rfl
    rw [hw]
    refine congrArg (_ * ·) ?_
    obtain ⟨s, hs, htw⟩ := translateWaveC_add_eq_smul a Q Φ
    rw [htw]
    have hsm : partSingleMean2DC p l (fun η => (s:ℂ) * translateWaveC Q (translateWaveC a Φ) η) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P ((fun η => (s:ℂ) * translateWaveC Q (translateWaveC a Φ) η)) ω) (cube q 0)) =
        partSingleMean2DC p l (translateWaveC Q (translateWaveC a Φ)) (fun P ω =>
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P ((translateWaveC Q (translateWaveC a Φ))) ω) (cube q 0)) := by
      unfold partSingleMean2DC Law.mean
      refine Finset.sum_congr rfl fun P _ => congrArg _ <|
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by
          dsimp only; rw [partSpinLabelWeight_smul P hs, partRawPair_smul P hs])
    rw [hsm]
    exact (partSingleMean2D_untrunc_shift_corner hp h2l hL K hkq hk0 τ η (translateWaveC a Φ) hQ).2
  rw [Finset.sum_congr rfl hQ_eq]
  unfold Law.mean partSingleMean2DC
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  unfold Law.mean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  have hint : ∀ Q ∈ Outside.enlargedCorners .d2 L q 1 z, Integrable (fun ω =>
      partSpinLabelWeight P (translateWaveC a Φ) ω *
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (translateWaveC a Φ) ω) (cube q Q))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun Q _ => by
    refine integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P (translateWaveC a Φ) ω *
        Outside.untruncBadCharge K (2 * η) Ω₀
          (partRawPair P (translateWaveC a Φ) ω) (cube q Q)) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P (translateWaveC a Φ)
      (measurable_part_badCharge_and_empty K η P Ω₀ (cube q Q) (translateWaveC a Φ)).1
      (M := (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ))) fun ω => ?_
    classical
    rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
      · exact le_rfl)]
    unfold Outside.untruncBadCharge
    have hle : ∑ z ∈ K.inside (cube q Q),
        (if Outside.untruncBad R (2 * η) Ω₀ (partRawPair P (translateWaveC a Φ) ω) (K.large z)
         then 1 + (partRawPair P (translateWaveC a Φ) ω).localTrace (K.large z) else 0) ≤
        ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) := by
      refine (Finset.sum_le_sum fun z _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      split_ifs
      · have htr_le : (partRawPair P (translateWaveC a Φ) ω).localTrace (K.large z) ≤
            (torusSites .d2 L : ℝ) := by
          have h1 := localTrace_le_card_2d (partRawPair P (translateWaveC a Φ) ω) (K.large z)
          have h2 : (K.large z).card ≤ torusSites .d2 L := by
            simpa [Finset.card_univ, card_site, torusSites] using Finset.card_le_card (Finset.subset_univ (K.large z))
          exact h1.trans (Nat.cast_le.mpr h2)
        linarith
      · positivity
    have hconst : ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) =
        (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hle, hconst]
  change (∑ Q ∈ Outside.enlargedCorners .d2 L q 1 z, ∫ ω, partSpinLabelWeight P (translateWaveC a Φ) ω *
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P (translateWaveC a Φ) ω) (cube q Q)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = _
  rw [← MeasureTheory.integral_finsetSum _ hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  unfold Outside.untruncBadCharge
  exact congrArg (_ * ·) (local_tile K hkq hk0 hL z _)


end Marginal.WideCost

end FixedU
