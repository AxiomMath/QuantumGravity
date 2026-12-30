import QG.Canonical.FlagStock
import QG.Scalar.Laboratory.Paths.PathCoordinateJoin
import QG.Witness.MatrixEntries

/-! Products of full column families and their occupation projections. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

set_option autoImplicit false

variable {H K L : Hilbert} {α β : Type}

private theorem stationColumns_total (F : Columns H α) :
    Total (fun p : α × F.rem.E => F.V p.1 p.2) := by
  apply (totalSpan _).mpr
  apply F.total.mono
  apply Submodule.span_mono
  intro v hv
  obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hv
  exact ⟨(i, u), rfl⟩

/-- The two number tags are paired on the original apparatus, with both
multiplicities still present in the column. -/
def stationPairColumn (J : Split H K L) (F : Columns H α) (R : Columns K β)
    (p : (α × β) × (F.rem.E × R.rem.E)) : L.E :=
  J.pair (F.V p.1.1 p.2.1) (R.V p.1.2 p.2.2)

theorem stationPairColumn_total (J : Split H K L) (F : Columns H α) (R : Columns K β) :
    Total (stationPairColumn J F R) := by
  have h := pair_total_of_total J (stationColumns_total F) (stationColumns_total R)
  apply (totalSpan _).mpr
  apply ((totalSpan _).mp h).mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨⟨a, v⟩, ⟨b, u⟩⟩, rfl⟩
  exact ⟨((a, b), (v, u)), rfl⟩

theorem stationPairColumn_inner (J : Split H K L) (F : Columns H α) (R : Columns K β)
    (p q : (α × β) × (F.rem.E × R.rem.E)) :
    ⟪stationPairColumn J F R p, stationPairColumn J F R q⟫_ℂ =
      if p.1 = q.1 then ⟪p.2.1, q.2.1⟫_ℂ * ⟪p.2.2, q.2.2⟫_ℂ else 0 := by
  rcases p with ⟨⟨a, b⟩, ⟨u, v⟩⟩
  rcases q with ⟨⟨a', b'⟩, ⟨u', v'⟩⟩
  simp only [stationPairColumn, J.inner, Prod.mk.injEq]
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      simp only [(F.V a).inner_map_map, (R.V b).inner_map_map, and_self, ite_true]
    · simp only [R.orthogonal b b' hb, mul_zero, hb, and_false, ite_false]
  · simp only [F.orthogonal a a' ha, zero_mul, ha, false_and, ite_false]

private def stationColumnSpace (F : Columns H α) (s : Set α) : Submodule ℂ H.E :=
  (Submodule.span ℂ {v | ∃ i ∈ s, ∃ u, v = F.V i u}).topologicalClosure

/-- Orthogonal projection onto the complete columns with permitted tags.
The allowed set may contain infinitely many full occupation tags. -/
def stationColumnProjection (F : Columns H α) (s : Set α) : Op H :=
  let S := stationColumnSpace F s
  letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  S.starProjection

theorem stationColumnProjection_apply (F : Columns H α) (s : Set α) (i : α) (u : F.rem.E) :
    stationColumnProjection F s (F.V i u) = if i ∈ s then F.V i u else 0 := by
  let S := Submodule.span ℂ {v : H.E | ∃ j ∈ s, ∃ z, v = F.V j z}
  let _ : CompleteSpace S.topologicalClosure :=
    S.isClosed_topologicalClosure.completeSpace_coe
  change S.topologicalClosure.starProjection (F.V i u) = _
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    exact Submodule.starProjection_eq_self_iff.mpr
      (S.le_topologicalClosure (Submodule.subset_span ⟨i, hi, u, rfl⟩))
  · rw [ite_eq_right hi, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_closure]
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, hj, z, rfl⟩ := hv
      refine F.orthogonal j i ?_ z u
      rintro rfl
      exact hi hj
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul t a _ ha => rw [inner_smul_left, ha, mul_zero]

theorem stationColumnProjection_selfAdjoint (F : Columns H α) (s : Set α) :
    IsSelfAdjoint (stationColumnProjection F s) := by
  let S := stationColumnSpace F s
  let _ : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact isSelfAdjoint_starProjection S

theorem stationColumnProjection_norm (F : Columns H α) (s : Set α) :
    ‖stationColumnProjection F s‖ ≤ 1 := by
  let S := stationColumnSpace F s
  let _ : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact S.starProjection_norm_le

end QG.Scalar.Measurements.Stations
