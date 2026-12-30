import QG.Witness.Prescribed
import QG.ScalarModel.Transport

/-! Evaluate each calibration row at the prefix of values actually read.
The tolerance is checked on that prefix before advancing to the next row. -/

noncomputable section
namespace QG.Scalar.Integration
open ScalarModel Witness

variable {H : Hilbert}

def CalibrationRow.value (row : ScalarModel.CalibrationRow H) (r : List ℝ) : ℝ :=
  ((row.stock r).read (row.observe r)).re

def orderedReadings : List (ScalarModel.CalibrationRow H) → List ℝ → List ℝ
  | [], _ => []
  | row :: rows, r =>
    let v := CalibrationRow.value row r
    v :: orderedReadings rows (r ++ [v])

/-- Each tolerance is required at the reached prefix of the chosen rows. -/
def orderedTests : List (ScalarModel.CalibrationRow H) → List ℝ → Prop
  | [], _ => True
  | row :: rows, r =>
    let v := CalibrationRow.value row r
    |v - row.target r| ≤ row.tolerance ∧ orderedTests rows (r ++ [v])

theorem fits_iff_ordered (rows : List (ScalarModel.CalibrationRow H)) (r y : List ℝ) :
    Fits rows r y ↔ y = orderedReadings rows r ∧ orderedTests rows r := by
  induction rows generalizing r y with
  | nil => simp [Fits, orderedReadings, orderedTests]
  | cons row rows ih =>
    constructor
    · rintro ⟨v, tail, rfl, hv, ht, htail⟩
      change v = CalibrationRow.value row r at hv
      subst v
      obtain ⟨rfl, h⟩ := (ih _ _).mp htail
      exact ⟨rfl, ht, h⟩
    · rintro ⟨rfl, ht, htail⟩
      exact ⟨_, _, rfl, rfl, ht, (ih _ _).mpr ⟨rfl, htail⟩⟩

/-- The choice of active interventions remains a supplied predicate
on the actual requests, independent of the calibration recursion. -/
def operatingData (comparison : Comparison H)
    (inject : ∀ s v, comparison.inject s v = v)
    (phase : ∀ s t v, comparison.phaseShift s t v = v)
    (rows : List (ScalarModel.CalibrationRow H)) (tests : orderedTests rows [])
    (available : Request H → Bool) : OperatingData H where
  transitions := {A | Transport.overlap A}
  comparison := comparison
  inject := inject
  phase := phase
  calibrate := rows
  readings := orderedReadings rows []
  selected := (fits_iff_ordered rows [] _).mpr ⟨rfl, tests⟩
  available := available

end QG.Scalar.Integration
