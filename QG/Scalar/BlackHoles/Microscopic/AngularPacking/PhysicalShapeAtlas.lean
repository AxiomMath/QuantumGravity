import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeGrid
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonArmPatches

/-! Allocate the finite retained cells inside the exact open chart regions.
A second disjoint patch supplies all residual dates and unused labels. -/

noncomputable section

open Set
open QG.ScalarModel.BH.IdleLaw (Shape41)
open QG.Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalShapeGrid (Grid)

namespace QG.Scalar.Microscopic.PhysicalShapeAtlas

open PhysicalPolygonArmPatches (Allocation Index)

variable {ι κ α : Type*} {U V W : Set Shape41} {ρ : ℝ}
  (G : Grid U ρ κ) (tag : κ → Index ι)

private def cells (i : Index ι) : Set Shape41 :=
  ⋃ k : {k : κ // tag k = i}, Metric.ball (G.center k.val) ρ

private theorem cells_subset (i : Index ι) : cells G tag i ⊆ U :=
  iUnion_subset fun k => Metric.ball_subset_closedBall.trans (G.inside k.val)

/-- Each open region contains precisely its own finite cells and its
countable reserve in the separate open patch. -/
def allocate (T : Allocation ι V) (hU : U ⊆ W) (hV : V ⊆ W)
    (hUV : Disjoint U V) (hpos : ∀ y ∈ W, 0 < y 0) : Allocation ι W where
  region i := cells G tag i ∪ T.region i
  region_open i := (isOpen_iUnion fun _ => Metric.isOpen_ball).union (T.region_open i)
  region_nonempty i := (T.region_nonempty i).mono subset_union_right
  region_subset i := union_subset ((cells_subset G tag i).trans hU) ((T.region_subset i).trans hV)
  region_disjoint := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro y (hi | hi) (hj | hj)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hi
      obtain ⟨l, hl⟩ := mem_iUnion.mp hj
      have hkl : k.val ≠ l.val := fun h => hij (k.property.symm.trans ((congrArg tag h).trans l.property))
      exact disjoint_left.mp (G.disjoint_closedBalls hkl)
        (Metric.ball_subset_closedBall hk) (Metric.ball_subset_closedBall hl)
    · exact disjoint_left.mp hUV (cells_subset G tag i hi) (T.region_subset j hj)
    · exact disjoint_left.mp hUV (cells_subset G tag j hj) (T.region_subset i hi)
    · exact disjoint_left.mp (T.region_disjoint hij) hi hj
  base_positive := hpos

theorem region_subset (T : Allocation ι V) (hU : U ⊆ W) (hV : V ⊆ W)
    (hUV : Disjoint U V) (hpos : ∀ y ∈ W, 0 < y 0) (i : Index ι) :
    (allocate G tag T hU hV hUV hpos).region i ⊆ U ∪ V :=
  union_subset ((cells_subset G tag i).trans subset_union_left)
    ((T.region_subset i).trans subset_union_right)

/-- Restrict to labels of one region, with a closed inner cell of half
the outer radius so its support lies inside the open chart. -/
def innerGrid (T : Allocation ι V) (hU : U ⊆ W) (hV : V ⊆ W)
    (hUV : Disjoint U V) (hpos : ∀ y ∈ W, 0 < y 0) {i : Index ι}
    (f : α ↪ κ) (hf : ∀ l, tag (f l) = i) :
    Grid ((allocate G tag T hU hV hUV hpos).region i) (ρ / 2) α where
  center l := G.center (f l)
  radius_pos := half_pos G.radius_pos
  inside l := fun _ hy => Or.inl (mem_iUnion.mpr
    ⟨⟨f l, hf l⟩, Metric.closedBall_subset_ball (half_lt_self G.radius_pos) hy⟩)
  separated := by
    intro k l hkl
    have h := G.separated (f.injective.ne hkl)
    linarith [G.radius_pos]

end QG.Scalar.Microscopic.PhysicalShapeAtlas
