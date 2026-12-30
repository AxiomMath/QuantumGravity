import QG.Scalar.Scattering.Collision.Generators.BandedInteraction

/-! Compatible finite sums of unitary groups on mutually orthogonal cells. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel BoundedInteraction

variable {H : Hilbert}

/-- The groups act separately on a countable family of orthogonal cells and
fix the respective complements. The family may leave a common complement. -/
structure OrthogonalCellGroups (H : Hilbert) where
  P : ℕ → Op H
  idempotent : ∀ j, P j * P j = P j
  disjoint : ∀ i j, i ≠ j → P i * P j = 0
  G : ℕ → BoundedInteraction.Group H
  commute : ∀ j s v, P j ((G j).U s v) = (G j).U s (P j v)
  fixed : ∀ j s v, P j v = 0 → (G j).U s v = v

namespace OrthogonalCellGroups

variable (C : OrthogonalCellGroups H)

theorem projection_of_disjoint {i j : ℕ} (hij : i ≠ j) (v : H.E) :
    C.P i (C.P j v) = 0 :=
  DFunLike.congr_fun (C.disjoint i j hij) v

private theorem projection_of_idempotent (i : ℕ) (v : H.E) :
    C.P i (C.P i v) = C.P i v :=
  DFunLike.congr_fun (C.idempotent i) v

theorem row_displacement (j : ℕ) (s : ℝ) (v : H.E) :
    (C.G j).U s v - v = (C.G j).U s (C.P j v) - C.P j v := by
  have h := C.fixed j s (v - C.P j v) (by
    rw [map_sub, C.projection_of_idempotent, sub_self])
  rw [map_sub] at h
  calc
    _ = ((C.G j).U s v - (C.G j).U s (C.P j v)) - (v - C.P j v) +
        ((C.G j).U s (C.P j v) - C.P j v) := by abel
    _ = _ := by rw [h, sub_self, zero_add]

theorem projection_other_row {i j : ℕ} (hij : i ≠ j) (s : ℝ) (v : H.E) :
    C.P i ((C.G j).U s v) = C.P i v := by
  have hG : C.P j ((C.G j).U s (C.P j v)) = (C.G j).U s (C.P j v) := by
    rw [C.commute, C.projection_of_idempotent]
  have h : C.P i (((C.G j).U s v) - v) = 0 := by
    rw [C.row_displacement, map_sub, C.projection_of_disjoint hij, sub_zero]
    exact (congrArg (C.P i) hG).symm.trans (C.projection_of_disjoint hij _)
  simpa only [map_sub, sub_eq_zero] using h

private def finiteGroup (s : ℝ) : ℕ → Unitary H H
  | 0 => LinearIsometryEquiv.refl ℂ H.E
  | N+1 => (finiteGroup s N).trans ((C.G N).U s)

private theorem projection_prefix (N j : ℕ) (s : ℝ) (v : H.E) :
    C.P j (C.finiteGroup s N v) =
      if j < N then (C.G j).U s (C.P j v) else C.P j v := by
  induction N with
  | zero => simp [finiteGroup]
  | succ N ih =>
    change C.P j ((C.G N).U s (C.finiteGroup s N v)) = _
    by_cases h : j = N
    · subst j
      rw [C.commute, ih, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
    · rw [C.projection_other_row h, ih]
      simp only [show j < N + 1 ↔ j < N by omega]

private theorem prefix_apply (N : ℕ) (s : ℝ) (v : H.E) :
    C.finiteGroup s N v = v + ∑ j ∈ Finset.range N, ((C.G j).U s (C.P j v) - C.P j v) := by
  induction N with
  | zero => simp [finiteGroup]
  | succ N ih =>
    change (C.G N).U s (C.finiteGroup s N v) = _
    have he := C.row_displacement N s (C.finiteGroup s N v)
    rw [C.projection_prefix, ite_eq_right (Nat.lt_irrefl _)] at he
    rw [sub_eq_iff_eq_add.mp he, ih, Finset.sum_range_succ]
    abel

private theorem prefix_group (N : ℕ) (s t : ℝ) (v : H.E) :
    C.finiteGroup s N (C.finiteGroup t N v) = C.finiteGroup (s+t) N v := by
  rw [C.prefix_apply N s, C.prefix_apply N (s+t)]
  suffices he : (∑ j ∈ Finset.range N, ((C.G j).U t (C.P j v) - C.P j v)) +
      ∑ j ∈ Finset.range N,
        ((C.G j).U s (C.P j (C.finiteGroup t N v)) - C.P j (C.finiteGroup t N v)) =
      ∑ j ∈ Finset.range N, ((C.G j).U (s+t) (C.P j v) - C.P j v) by
    conv_lhs => lhs; rw [C.prefix_apply N t v]
    rw [add_assoc, he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [C.projection_prefix, ite_eq_left (Finset.mem_range.mp hj), (C.G j).add]
  abel

private theorem prefix_continuous (N : ℕ) (v : H.E) :
    Continuous fun s => C.finiteGroup s N v := by
  simp only [C.prefix_apply]
  exact continuous_const.add (continuous_finsetSum _ fun j _ =>
    ((C.G j).continuous (C.P j v)).sub continuous_const)

private def core (N : ℕ) : Submodule ℂ H.E := ⨅ j ≥ N, (C.P j).ker

private theorem mem_core (N : ℕ) (v : H.E) :
    v ∈ C.core N ↔ ∀ j ≥ N, C.P j v = 0 := by
  simp [core]

private theorem prefix_stable (N D : ℕ) (hND : N ≤ D) {v : H.E}
    (hv : v ∈ C.core N) (s : ℝ) : C.finiteGroup s D v = C.finiteGroup s N v := by
  rw [C.prefix_apply D s, C.prefix_apply N s]
  congr 1
  apply (Finset.sum_subset (Finset.range_mono hND) _).symm
  intro j _ hj
  have h : C.P j v = 0 := (C.mem_core N v).mp hv j (by simpa using hj)
  rw [h, map_zero, sub_zero]

/-- The finite prefixes agree exactly on each initial collection of cells
together with the common complement. -/
def exhaustion (hdense : Dense (⋃ n, (C.core n : Set H.E))) : EnergyExhaustion.Family H ℕ where
  core := C.core
  mono := by
    intro N D h v hv
    exact (C.mem_core D v).mpr fun j hj => (C.mem_core N v).mp hv j (h.trans hj)
  dense := hdense
  cutoffGroup N s := C.finiteGroup s N
  add := C.prefix_group
  continuous := C.prefix_continuous
  preserves := by
    intro N v hv t
    apply (C.mem_core N _).mpr
    intro j hj
    rw [C.projection_prefix, ite_eq_right (not_lt.mpr hj), (C.mem_core N v).mp hv j hj]
  consistent := fun h hv s => C.prefix_stable _ _ h hv s

theorem mem_exhaustion_core (hdense : Dense (⋃ n, (C.core n : Set H.E))) (N : ℕ) (v : H.E) :
    v ∈ (C.exhaustion hdense).core N ↔ ∀ j ≥ N, C.P j v = 0 :=
  C.mem_core N v

theorem exhaustion_group_apply (hdense : Dense (⋃ n, (C.core n : Set H.E))) (N : ℕ)
    (v : H.E) (hv : ∀ j ≥ N, C.P j v = 0) (s : ℝ) :
    (C.exhaustion hdense).unitaryGroup s v =
      v + ∑ j ∈ Finset.range N, ((C.G j).U s (C.P j v) - C.P j v) := by
  exact ((C.exhaustion hdense).unitaryGroup_apply_eq (le_refl N) ((C.mem_core N v).mpr hv) s).trans
    (C.prefix_apply N s v)

theorem exhaustion_group_on_cell (hdense : Dense (⋃ n, (C.core n : Set H.E)))
    (j : ℕ) (v : H.E) (s : ℝ) :
    (C.exhaustion hdense).unitaryGroup s (C.P j v) = (C.G j).U s (C.P j v) := by
  rw [C.exhaustion_group_apply hdense (j+1) (C.P j v)
    (fun i hi => C.projection_of_disjoint (by omega : i ≠ j) v)]
  rw [Finset.sum_eq_single j]
  · rw [C.projection_of_idempotent, add_sub_cancel]
  · intro i _ hi
    rw [C.projection_of_disjoint hi, map_zero, sub_zero]
  · exact fun hj => (hj (Finset.mem_range.mpr (Nat.lt_succ_self j))).elim

theorem exhaustion_group_commutes_cell (hdense : Dense (⋃ n, (C.core n : Set H.E)))
    (j : ℕ) (v : H.E) (s : ℝ) :
    C.P j ((C.exhaustion hdense).unitaryGroup s v) = (C.G j).U s (C.P j v) := by
  have hl := ((C.P j).continuous.tendsto _).comp ((C.exhaustion hdense).unitaryGroup_tendsto s v)
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  change (C.G j).U s (C.P j v) = C.P j (C.finiteGroup s n v)
  rw [C.projection_prefix, ite_eq_left hn]

end OrthogonalCellGroups
end QG.Scalar.Scattering
