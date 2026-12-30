import QG.Canonical.Stations
import Mathlib.Data.Fintype.Pi

/-! The finite product of the six enabled Fourier readout ranges. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel.Stations (Record levels)

set_option autoImplicit false

def enabledPilotRecords (N : ℕ) (K : Fin 6 → ℝ) : Finset Record :=
  Fintype.piFinset fun i => Finset.range (levels N i (K i))

theorem mem_enabledPilotRecords {N : ℕ} {K : Fin 6 → ℝ} {r : Record} :
    r ∈ enabledPilotRecords N K ↔ ∀ i, r i < levels N i (K i) := by
  simp only [enabledPilotRecords, Fintype.mem_piFinset, Finset.mem_range]

theorem card_enabledPilotRecords (N : ℕ) (K : Fin 6 → ℝ) :
    (enabledPilotRecords N K).card = ∏ i, levels N i (K i) := by
  simp only [enabledPilotRecords, Fintype.card_piFinset, Finset.card_range]

end QG.Scalar.Measurements.Stations
