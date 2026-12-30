import QG.Scalar.Scattering.UpperClock.Operators.UpperCellGraphCore
import QG.Scalar.Scattering.UpperClock.Operators.OrthogonalCellGroups
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds

/-! Assembly of the full upper cell groups on the canonical energy mesh. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay LogMass RadialGroup Spectral QG.Scalar.Scattering

open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private core mem_core from QG.Scalar.Scattering.UpperClock.Operators.OrthogonalCellGroups

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ} {d : Design c M}
variable (h : FullCollisionCoreBounds p A)
variable {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
variable (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
  (T : Carrier h.fullSignedRealization ϑ width)

private theorem emptyEnergyProjection (x : Realized c) : x.F.energy.P ∅ = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have he := x.F.energy.mass v (∅ : Set ℝ) MeasurableSet.empty
  rw [measureReal_empty] at he
  exact norm_eq_zero.mp (by nlinarith [he])

private def upperFullCellGroups : OrthogonalCellGroups h.fullSignedRealization.H where
  P := cellProjection h.fullSignedRealization M
  idempotent := cellProjection_idempotent _ _
  disjoint i j hij := by
    change h.fullSignedRealization.F.energy.P (cellEvent c M i) *
      h.fullSignedRealization.F.energy.P (cellEvent c M j) = 0
    rw [← h.fullSignedRealization.F.energy.inter _ _ (cellEvent_measurable c M i) (cellEvent_measurable c M j),
      disjoint_iff_inter_eq_empty.mp (cellEvent_pairwiseDisjoint c M hij)]
    exact emptyEnergyProjection h.fullSignedRealization
  G := upperFullCellGroup h F hc T
  commute := upperFullCellGroup_commutes_cell h F hc T
  fixed := fun j s v hv => by
    have he : (1 - cellProjection h.fullSignedRealization M j) v = v := by
      change v - cellProjection h.fullSignedRealization M j v = v
      rw [hv, sub_zero]
    simpa only [he] using upperFullCellGroup_fixes_complement h F hc T j s v

private theorem cellProjection_zero_of_energy {D : ℝ} {v : h.fullSignedRealization.H.E}
    (hD : boundedEnergy h.fullSignedRealization D v) {j : ℕ} (hj : D < c.mass * M.edge j) :
    cellProjection h.fullSignedRealization M j v = 0 := by
  let x' := h.fullSignedRealization
  have hi : cellEvent c M j ∩ Iic D = ∅ := by
    rw [cellEvent_eq_Ico]
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ he => (not_le_of_gt (hj.trans_le he.1.1)) he.2
  have he : x'.F.energy.P (Iic D) v = v := hD
  rw [← he]
  change (x'.F.energy.P (cellEvent c M j) * x'.F.energy.P (Iic D)) v = 0
  rw [← x'.F.energy.inter _ _ (cellEvent_measurable c M j) measurableSet_Iic, hi,
    emptyEnergyProjection x', zero_apply]

private theorem upperFullCells_eventually_zero {D : ℝ} {v : h.fullSignedRealization.H.E}
    (hD : boundedEnergy h.fullSignedRealization D v) :
    ∃ N : ℕ, ∀ j ≥ N, cellProjection h.fullSignedRealization M j v = 0 := by
  obtain ⟨N, hN⟩ := ((tendsto_atTop.mp M.unbounded) (D / c.mass + 1)).exists
  refine ⟨N, fun j hj => cellProjection_zero_of_energy h hD ?_⟩
  have he := hN.trans (M.ordered.monotone hj)
  have hw : D/c.mass < M.edge j := (lt_add_one _).trans_le he
  simpa only [mul_comm c.mass] using (div_lt_iff₀ (upperMass_pos c)).mp hw

private theorem upperFullCells_dense :
    Dense (⋃ n, (core (upperFullCellGroups h F hc T) n : Set h.fullSignedRealization.H.E)) := by
  apply (dense_collisionCore h.fullSignedRealization).mono
  rintro v ⟨_, D, hv, _⟩
  obtain ⟨N, hN⟩ := upperFullCells_eventually_zero h (M := M) hv
  exact mem_iUnion.mpr ⟨N, (mem_core (upperFullCellGroups h F hc T) N v).mpr hN⟩

/-- The global upper insertion group on the full signed realization, with
the identity action below the upper threshold. -/
def upperFullGroup : BoundedInteraction.Group h.fullSignedRealization.H :=
  ((upperFullCellGroups h F hc T).exhaustion (upperFullCells_dense h F hc T)).exhaustionGroup

theorem upperFullGroup_on_cell (j : ℕ) (s : ℝ) (v : h.fullSignedRealization.H.E) :
    (upperFullGroup h F hc T).U s (cellProjection h.fullSignedRealization M j v) =
      (upperFullCellGroup h F hc T j).U s (cellProjection h.fullSignedRealization M j v) :=
  (upperFullCellGroups h F hc T).exhaustion_group_on_cell (upperFullCells_dense h F hc T) j v s

theorem upperFullGroup_projection (j : ℕ) (s : ℝ) (v : h.fullSignedRealization.H.E) :
    cellProjection h.fullSignedRealization M j ((upperFullGroup h F hc T).U s v) =
      (upperFullCellGroup h F hc T j).U s (cellProjection h.fullSignedRealization M j v) :=
  (upperFullCellGroups h F hc T).exhaustion_group_commutes_cell (upperFullCells_dense h F hc T) j v s

private theorem upperFullGroup_fixes_common (v : h.fullSignedRealization.H.E)
    (hv : ∀ j, cellProjection h.fullSignedRealization M j v = 0) (s : ℝ) :
    (upperFullGroup h F hc T).U s v = v := by
  have he := (upperFullCellGroups h F hc T).exhaustion_group_apply (upperFullCells_dense h F hc T)
    0 v (fun j _ => hv j) s
  change (upperFullGroup h F hc T).U s v = _ at he
  simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using he

private theorem upperBelow_disjoint (j : ℕ) :
    Disjoint (cellEvent c M j) (Iio (c.mass * M.B)) := by
  rw [cellEvent_eq_Ico]
  apply disjoint_left.mpr
  intro e he he'
  have hh : c.mass * M.B ≤ c.mass * M.edge j :=
    mul_le_mul_of_nonneg_left (M.first ▸ M.ordered.monotone (Nat.zero_le j)) (upperMass_pos c).le
  exact he'.not_ge (hh.trans he.1)

theorem upperFullGroup_fixes_below (s : ℝ) (v : h.fullSignedRealization.H.E) :
    (upperFullGroup h F hc T).U s (h.fullSignedRealization.F.energy.P (Iio (c.mass * M.B)) v) =
      h.fullSignedRealization.F.energy.P (Iio (c.mass * M.B)) v := by
  apply upperFullGroup_fixes_common h F hc T _ _ s
  intro j
  let x' := h.fullSignedRealization
  change (x'.F.energy.P (cellEvent c M j) * x'.F.energy.P (Iio (c.mass * M.B))) v = 0
  rw [← x'.F.energy.inter _ _ (cellEvent_measurable c M j) measurableSet_Iio,
    disjoint_iff_inter_eq_empty.mp (upperBelow_disjoint (c := c) (M := M) j),
    emptyEnergyProjection x', zero_apply]

theorem upperFullGroup_fixes_protected (j : ℕ)
    (hid : protectedSpace V F j * protectedSpace V F j = protectedSpace V F j)
    (s : ℝ) (v : h.fullSignedRealization.H.E) :
    (upperFullGroup h F hc T).U s (protectedSpace V F j v) = protectedSpace V F j v := by
  have hP : cellProjection h.fullSignedRealization M j (protectedSpace V F j v) = protectedSpace V F j v :=
    DFunLike.congr_fun (protectedSpace_cell_left F j) v
  conv_lhs => rw [← hP, upperFullGroup_on_cell, hP]
  exact upperFullCellGroup_fixes_protected h F hc T j hid s v

private theorem upperCellAction_zero_beyond (j : ℕ) (u : collisionCoreSubmodule h.fullSignedRealization)
    (hu : cellProjection h.fullSignedRealization M j u = 0) :
    upperCellAction h.fullSignedRealization_generator F hc T j u = 0 := by
  have he := upperCellAction_project_input h.fullSignedRealization_generator F hc T
    (carrier_star_eq_neg T) j u 0 (by simpa only [Submodule.coe_zero] using hu.symm)
  exact he.symm.trans (map_zero _)

theorem upperFullGroup_derivative_of_support (u : collisionCoreSubmodule h.fullSignedRealization)
    (N : ℕ) (hu : ∀ j ≥ N, cellProjection h.fullSignedRealization M j u = 0) :
    HasDerivAt (fun s => (upperFullGroup h F hc T).U s u)
      (∑ j ∈ Finset.range N, upperCellAction h.fullSignedRealization_generator F hc T j u) 0 := by
  let x' := h.fullSignedRealization
  let P (j : ℕ) := cellProjection x' M j
  let G := upperFullGroup h F hc T
  let A (j : ℕ) := upperCellAction h.fullSignedRealization_generator F hc T j
  have hG (s : ℝ) : G.U s u = (u : x'.H.E) +
      ∑ j ∈ Finset.range N, ((upperFullCellGroup h F hc T j).U s (P j u) - P j u) :=
    (upperFullCellGroups h F hc T).exhaustion_group_apply (upperFullCells_dense h F hc T) N u hu s
  obtain ⟨n, _, _, hn⟩ := u.property
  have hd (j : ℕ) : HasDerivAt (fun s => (upperFullCellGroup h F hc T j).U s (P j u) - P j u) (A j u) 0 := by
    let w : collisionCoreSubmodule x' := ⟨P j u, n, c.mass * M.edge (j+1),
      cellProjection_boundedEnergy x' M j u, cellProjection_count x' M j n hn⟩
    have hw := (upperFullCellGroup_derivative h F hc T j w).sub_const (P j u)
    rw [upperCellAction_project_input h.fullSignedRealization_generator F hc T
      (carrier_star_eq_neg T) j u w rfl] at hw
    exact hw
  rw [show (fun s => G.U s u) = _ from funext hG]
  simpa only [Pi.add_def, zero_add, A] using (hasDerivAt_const 0 (u : x'.H.E)).add
    (HasDerivAt.fun_sum fun j _ => hd j)

/-- The global derivative has the exact canonical upper form, with a finite
cell sum on each bounded-energy collision-core input. -/
theorem upperFullGroup_entries :
    ∀ u v : collisionCoreSubmodule h.fullSignedRealization, ∀ y,
      HasDerivAt (fun s => (upperFullGroup h F hc T).U s u) y 0 →
      ∀ N, upperEntry d V F T.op N u v ⟪(v : h.fullSignedRealization.H.E), y⟫_ℂ := by
  intro u v y hy N
  obtain ⟨_, E, hE, _⟩ := u.property
  obtain ⟨m, hm⟩ := upperFullCells_eventually_zero h (M := M) hE
  let A (j : ℕ) := upperCellAction h.fullSignedRealization_generator F hc T j
  let row (j : ℕ) := ⟪(v : h.fullSignedRealization.H.E), A j u⟫_ℂ
  have he := (upperFullGroup_derivative_of_support h F hc T u m hm).unique hy
  refine ⟨row, ?_, fun j => upperCellAction_totalEntry h.fullSignedRealization_generator F hc T j u v⟩
  rw [← he, inner_sum]
  exact hasSum_sum_of_ne_finset_zero fun j hj => by
    change ⟪(v : h.fullSignedRealization.H.E), upperCellAction h.fullSignedRealization_generator F hc T j u⟫_ℂ = 0
    rw [upperCellAction_zero_beyond h F hc T j u
      (hm j (by simpa using hj)), inner_zero_right]

end QG.Canonical.UpperClock
