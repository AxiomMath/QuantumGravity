import QG.Scalar.Scattering.PairComparison.PairUpperCell
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellAssembly

/-! The orthogonal energy-cell assembly of the pair upper group. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical RadialDelay LogMass UpperClock

set_option autoImplicit false

open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private emptyEnergyProjection upperBelow_disjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCellAssembly
open private core mem_core from QG.Scalar.Scattering.UpperClock.Operators.OrthogonalCellGroups

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
variable (F : CellFrame.Data x M X) (hc : CompressionCount d V F) (T : Carrier x ϑ width)

private def pairUpperCells : OrthogonalCellGroups x.H where
  P := cellProjection x M
  idempotent := cellProjection_idempotent x M
  disjoint i j hij := by
    change x.F.energy.P (cellEvent c M i) * x.F.energy.P (cellEvent c M j) = 0
    rw [← x.F.energy.inter _ _ (cellEvent_measurable c M i) (cellEvent_measurable c M j),
      disjoint_iff_inter_eq_empty.mp (cellEvent_pairwiseDisjoint c M hij), emptyEnergyProjection]
  G := pairUpperCellGroup p A hA F hc T
  commute := pairUpperCellGroup_commutes_cell p A hA F hc T
  fixed j s v hv := by
    have he : (1 - cellProjection x M j) v = v := by
      change v - cellProjection x M j v = v
      rw [hv, sub_zero]
    simpa only [he] using pairUpperCellGroup_fixes_complement p A hA F hc T j s v

private theorem pairUpperCells_eventually_zero (M : UpperMesh) {D : ℝ} {v : x.H.E}
    (hD : boundedEnergy x D v) : ∃ N : ℕ, ∀ j ≥ N, cellProjection x M j v = 0 := by
  obtain ⟨N, hN⟩ := ((tendsto_atTop.mp M.unbounded) (D / c.mass + 1)).exists
  refine ⟨N, fun j hj => ?_⟩
  have hw : D / c.mass < M.edge j := (lt_add_one _).trans_le (hN.trans (M.ordered.monotone hj))
  have hjD : D < c.mass * M.edge j := by
    simpa only [mul_comm c.mass] using (div_lt_iff₀ (upperMass_pos c)).mp hw
  have he : cellEvent c M j ∩ Iic D = ∅ := by
    rw [cellEvent_eq_Ico]
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => (hjD.trans_le h.1.1).not_ge h.2
  rw [← show x.F.energy.P (Iic D) v = v from hD]
  change (x.F.energy.P (cellEvent c M j) * x.F.energy.P (Iic D)) v = 0
  rw [← x.F.energy.inter _ _ (cellEvent_measurable c M j) measurableSet_Iic, he,
    emptyEnergyProjection, zero_apply]

private theorem pairUpperCells_dense :
    Dense (⋃ n, (core (pairUpperCells p A hA F hc T) n : Set x.H.E)) := by
  apply (dense_collisionCore x).mono
  rintro v ⟨_, D, hD, _⟩
  obtain ⟨N, hN⟩ := pairUpperCells_eventually_zero M hD
  exact mem_iUnion.mpr ⟨N, (mem_core (pairUpperCells p A hA F hc T) N v).mpr hN⟩

/-- The global pair upper group is the exhaustion of the pair energy-cell groups. -/
def pairUpperGroup : BoundedInteraction.Group x.H :=
  ((pairUpperCells p A hA F hc T).exhaustion (pairUpperCells_dense p A hA F hc T)).exhaustionGroup

theorem pairUpperGroup_on_cell (j : ℕ) (s : ℝ) (v : x.H.E) :
    (pairUpperGroup p A hA F hc T).U s (cellProjection x M j v) =
      (pairUpperCellGroup p A hA F hc T j).U s (cellProjection x M j v) :=
  (pairUpperCells p A hA F hc T).exhaustion_group_on_cell (pairUpperCells_dense p A hA F hc T) j v s

theorem pairUpperGroup_projection (j : ℕ) (s : ℝ) (v : x.H.E) :
    cellProjection x M j ((pairUpperGroup p A hA F hc T).U s v) =
      (pairUpperCellGroup p A hA F hc T j).U s (cellProjection x M j v) :=
  (pairUpperCells p A hA F hc T).exhaustion_group_commutes_cell
    (pairUpperCells_dense p A hA F hc T) j v s

private theorem pairUpperGroup_apply (N : ℕ) (v : x.H.E)
    (hv : ∀ j ≥ N, cellProjection x M j v = 0) (s : ℝ) :
    (pairUpperGroup p A hA F hc T).U s v =
      v + ∑ j ∈ Finset.range N, ((pairUpperCellGroup p A hA F hc T j).U s v - v) := by
  let C := pairUpperCells p A hA F hc T
  calc
    _ = v + ∑ j ∈ Finset.range N, ((C.G j).U s (C.P j v) - C.P j v) :=
      C.exhaustion_group_apply (pairUpperCells_dense p A hA F hc T) N v hv s
    _ = _ := congrArg (v + ·) (Finset.sum_congr rfl fun j _ => (C.row_displacement j s v).symm)

theorem pairUpperGroup_fixes_below (s : ℝ) (v : x.H.E) :
    (pairUpperGroup p A hA F hc T).U s (x.F.energy.P (Iio (c.mass * M.B)) v) =
      x.F.energy.P (Iio (c.mass * M.B)) v := by
  have hzero (j : ℕ) : cellProjection x M j (x.F.energy.P (Iio (c.mass * M.B)) v) = 0 := by
    change (x.F.energy.P (cellEvent c M j) * x.F.energy.P (Iio (c.mass * M.B))) v = 0
    rw [← x.F.energy.inter _ _ (cellEvent_measurable c M j) measurableSet_Iio,
      disjoint_iff_inter_eq_empty.mp (upperBelow_disjoint (c := c) (M := M) j),
      emptyEnergyProjection, zero_apply]
  simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using
    pairUpperGroup_apply p A hA F hc T 0 _ (fun j _ => hzero j) s

theorem pairUpperGroup_fixes_protected (j : ℕ)
    (hid : protectedSpace V F j * protectedSpace V F j = protectedSpace V F j)
    (s : ℝ) (v : x.H.E) :
    (pairUpperGroup p A hA F hc T).U s (protectedSpace V F j v) = protectedSpace V F j v := by
  have hp : cellProjection x M j (protectedSpace V F j v) = protectedSpace V F j v :=
    DFunLike.congr_fun (protectedSpace_cell_left F j) v
  rw [← hp, pairUpperGroup_on_cell, hp]
  exact pairUpperCellGroup_fixes_protected p A hA F hc T j hid s v

end QG.Scalar.Scattering
