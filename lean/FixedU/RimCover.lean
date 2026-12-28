-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ContourExterior
public import WeakExchange.ExteriorShape
public import WeakExchange.AbsorbRadii
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.Outside
open WeakExchange.Absorb WeakExchange.CellSurface

variable {d : Dim} {L q M r m l k : ℕ} [NeZero L]
  {u : V d L → Kind} {I : Region d L}

/-- A site in the exterior edge strip is within three cube steps of
the outer region. Its own grid corner is therefore rich. -/
lemma rim_corner_rich (D : Grid d L q) (hq : 2 ≤ q)
    (hr : 3 ≤ r) (hk : k ≤ q)
    (hin : I ⊆ thicken d (2 * (q : ℝ)) (outerRegion d L q u r))
    {x : V d L} (hx : x ∈ Spin.edgeStrip (d := d) k Iᶜ) :
    (u (Whitney.cornerOf (d := d) q x)).rich := by
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  have hyI : y ∈ I := by simpa using hy
  obtain ⟨_,z,hz,hyz⟩ := Finset.mem_filter.mp (hin hyI)
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hxy' : torusMaxDist x y ≤ q :=
    maxdist_of_graph (d := d) (by omega) (hxy.trans hk)
  have hyz' : torusMaxDist y z ≤ 2 * q := by exact_mod_cast hyz
  have hzx : torusMaxDist z x ≤ 3 * q := by
    rw [Whitney.torusMaxDist_comm (d := d) z x]
    exact (Whitney.torusMaxDist_triangle (d := d) x y z).trans
      ((Nat.add_le_add hxy' hyz').trans (by omega))
  have hcorner := Exterior.corners_near D (x := z) (y := x) (k := 3) hzx
  by_contra hnr
  exact (mem_outerRegion_iff D.positive D.divides u r z).mp hz
    ⟨Whitney.cornerOf (d := d) q x, Whitney.cornerOf_mem_corners x,
      hnr, hcorner.trans (Nat.mul_le_mul_right q hr)⟩

/-- With the reading condition from `RegionBound`, the strip corner
is actually full. The exterior localization places it within `r + 2`
cube steps of a non-rich corner. -/
lemma rim_corner_full (D : Grid d L q) (hq : 2 ≤ q)
    (hp : CellParams L m l) (hlq : 8 * l ≤ q)
    (hr : 3 ≤ r) (hrM : r + 2 ≤ M) (hk : k ≤ q)
    (hread : ∀ a ∈ corners d L q, ¬ (u a).rich →
      ∀ z ∈ corners d L q, near (d := d) q M a z → u z ≠ .unread)
    (hi : 0 < (Exterior.law hq m l (outerRegion d L q u r)).weight I)
    {x : V d L} (hx : x ∈ Spin.edgeStrip (d := d) k Iᶜ) :
    u (Whitney.cornerOf (d := d) q x) = .full := by
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  obtain ⟨hin,hout⟩ := Exterior.snapped_loc hp hlq hqL hi
  have hrich := rim_corner_rich D hq hr hk hin hx
  obtain ⟨_,y,hy,hxy⟩ :=
    Finset.mem_filter.mp (hout (Finset.mem_filter.mp hx).1)
  have hy' : withinDist d L q u r (Whitney.cornerOf q y) :=
    not_not.mp (mt (mem_outerRegion_iff D.positive D.divides u r y).mpr
      (Finset.mem_compl.mp hy))
  have hd := Exterior.corners_near D (x := x) (y := y) (k := 2)
    (by exact_mod_cast hxy)
  rw [Whitney.torusMaxDist_comm] at hd
  have hM : withinDist d L q u M (Whitney.cornerOf q x) :=
    withinDist_mono hrM (withinDist_step hd hy')
  obtain ⟨a,ha,hna,had⟩ := hM
  have hnear : near (d := d) q M a (Whitney.cornerOf q x) := by
    unfold near
    rwa [Whitney.torusMaxDist_comm]
  exact hrich.resolve_right
    (hread a ha hna _ (Whitney.cornerOf_mem_corners x) hnear)

/-- Interior localization alone suffices for the non-void cover,
since both rich labels belong to `nonVoidCubes`. -/
lemma rim_cover_of_loc (D : Grid d L q) (hq : 2 ≤ q)
    (hr : 3 ≤ r) (hk : k ≤ q)
    (hin : I ⊆ thicken d (2 * (q : ℝ)) (outerRegion d L q u r)) :
    Spin.edgeStrip (d := d) k Iᶜ ⊆ nonVoidZone d L q u := by
  intro x hx
  have hrich := rim_corner_rich D hq hr hk hin hx
  have hc := Whitney.cornerOf_mem_corners (d := d) (q := q) x
  have hnv : u (Whitney.cornerOf (d := d) q x) ≠ .void := by
    intro hv
    rw [hv] at hrich
    simp [Kind.rich] at hrich
  have hm := Whitney.mem_cube_cornerOf (d := d) D.positive x
  exact Finset.mem_biUnion.mpr
    ⟨Whitney.cornerOf (d := d) q x, Finset.mem_filter.mpr ⟨hc,hnv⟩,
      Outside.cube_subset_enlarged hc hm⟩

/-- The covering hypothesis of `contour_exterior` for the snapped
law on the outer region. Valid in both dimensions. -/
theorem rim_cover (D : Grid d L q) (hq : 2 ≤ q)
    (hp : CellParams L m l) (hlq : 8 * l ≤ q)
    (hr : 3 ≤ r) (Z : Perturbation d) (hZ : max 1 Z.range ≤ q)
    (u : V d L → Kind) :
    ∀ I, 0 < (Exterior.law hq m l (outerRegion d L q u r)).weight I →
      Spin.edgeStrip (d := d) (max 1 Z.range) Iᶜ ⊆ nonVoidZone d L q u := by
  intro I hi
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  exact rim_cover_of_loc D hq hr hZ (Exterior.snapped_loc hp hlq hqL hi).1

/-- Simultaneous covering for every radius used by
`Absorb.step1_random_collar`, including the endpoint radii. -/
theorem rim_cover_radii (D : Grid d L q) (hq : 2 ≤ q)
    (hp : CellParams L m l) (hlq : 8 * l ≤ q)
    (Z : Perturbation d) (hZ : max 1 Z.range ≤ q)
    (u : V d L → Kind) (M : ℕ) :
    ∀ r : Radii M, ∀ I,
      0 < (Exterior.law hq m l (outerRegion d L q u r.1)).weight I →
      Spin.edgeStrip (d := d) (max 1 Z.range) Iᶜ ⊆ nonVoidZone d L q u := by
  intro r
  obtain ⟨hr,_⟩ := Finset.mem_Icc.mp r.2
  exact rim_cover D hq hp hlq (by omega : 3 ≤ r.1) Z hZ u

end FixedU
