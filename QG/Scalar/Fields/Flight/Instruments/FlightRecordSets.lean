import QG.Canonical.Stations

/-! A finite family covers all record sets with a uniform arm-level bound. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Stations

set_option autoImplicit false

theorem flight_record_sets (m : ℕ) :
    ∃ A : Set (Finset ScalarModel.Stations.Record), A.Finite ∧
      ∀ {c : Constants} {x : Realized c} {w : Field x}
        {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
        {P : Prior e χ b H} {N : ℕ} {l C : ℝ} (T : PilotPlan w P N l C),
        (∀ i r, (T.arms i r).P ≤ m) → T.records ∈ A := by
  classical
  let R : Finset ScalarModel.Stations.Record :=
    Finset.univ.image (fun q : Fin 6 → Fin (max 1 m) => fun i => (q i).val)
  refine ⟨(R.powerset : Set (Finset ScalarModel.Stations.Record)), R.powerset.finite_toSet, ?_⟩
  intro c x w e b χ H P N l C T hLevels
  change T.records ∈ R.powerset
  apply Finset.mem_powerset.mpr
  intro r hr
  have hBound (i : Fin 6) : r i < max 1 m := by
    have hOutcome := (T.all r).mp hr i
    split at hOutcome
    · exact (hOutcome.trans_le (hLevels i r)).trans_le (le_max_right _ _)
    · rw [hOutcome]
      exact zero_lt_one.trans_le (le_max_left _ _)
  let q : Fin 6 → Fin (max 1 m) := fun i => ⟨r i, hBound i⟩
  exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩

end QG.Scalar.Fields
