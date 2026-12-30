import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows
import QG.Scalar.Laboratory.Communication.Offers.FlagMass
import QG.Scalar.Laboratory.Communication.Offers.PilotDecision

/-! Mass of the ideal pilot flags and squared errors over both retained flags. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open private flaggedColumn_square_sum from QG.Scalar.Laboratory.Communication.Offers.FlagMass

set_option autoImplicit false

/-- The ideal pilot sends each column to the accept flag or the retained
reject flag with its full norm. -/
theorem idealPilotRow_two_flag_square_sum {H : Hilbert} {β : Type} (τ : State H)
    (enabled : Bool) (write : Iso H H) (l : β) :
    (∑' p : Bool × ℕ, ENNReal.ofReal
      (‖idealPilotRow enabled write l (τ.vec p.2) (if p.1 then none else some l)‖ ^ 2)) = 1 := by
  apply flaggedColumn_square_sum τ
  intro i
  cases enabled <;> simp [idealPilotRow, write.norm_map]

variable {c : Constants} {x : Realized c}

/-- The error across the two flags is the sum of the original per-flag errors. -/
theorem centreColumnError_two_flags (u v : Bool × ℕ → x.H.E) :
    (∑' p, ENNReal.ofReal (‖u p - v p‖ ^ 2)) =
      centreColumnError (fun i => u (true, i)) (fun i => v (true, i)) +
        centreColumnError (fun i => u (false, i)) (fun i => v (false, i)) := by
  rw [ENNReal.tsum_prod', tsum_fintype, Fintype.sum_bool]
  rfl

theorem centreColumnError_flag_le_total (u v : Bool × ℕ → x.H.E) (b : Bool) :
    centreColumnError (fun i => u (b, i)) (fun i => v (b, i)) ≤
      ∑' p, ENNReal.ofReal (‖u p - v p‖ ^ 2) := by
  rw [centreColumnError_two_flags]
  cases b
  · exact le_add_left (by rfl)
  · exact le_add_right (by rfl)

/-- Two centre-column errors at most η² give a joint squared error at most 2η². -/
theorem centreColumnError_two_flags_le (u v : Bool × ℕ → x.H.E) {η : ℝ}
    (hAccept : centreColumnError (fun i => u (true, i)) (fun i => v (true, i)) ≤ ENNReal.ofReal (η ^ 2))
    (hReject : centreColumnError (fun i => u (false, i)) (fun i => v (false, i)) ≤ ENNReal.ofReal (η ^ 2)) :
    (∑' p, ENNReal.ofReal (‖u p - v p‖ ^ 2)) ≤ ENNReal.ofReal (2 * η ^ 2) := by
  rw [centreColumnError_two_flags]
  calc
    _ ≤ ENNReal.ofReal (η ^ 2) + ENNReal.ofReal (η ^ 2) := add_le_add hAccept hReject
    _ = _ := by rw [← ENNReal.ofReal_add (sq_nonneg η) (sq_nonneg η), ← two_mul]

end QG.Scalar.Measurements.Laboratory
