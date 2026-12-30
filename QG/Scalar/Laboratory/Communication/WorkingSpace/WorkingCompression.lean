import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingSpectator

/-! Comparison with the lift of the physical zero-column compression. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition OccupationSeries

set_option autoImplicit false

variable {H : Hilbert} {ι : Type}

/-- Compress the physical operator to zero working occupation. -/
def workingZeroCompression (D : Columns H (ι → ℕ)) (Q : Op H) : Op D.rem :=
  let J := (D.V 0).toContinuousLinearMap
  J.adjoint.comp (Q.comp J)

theorem workingZeroCompression_norm_le (D : Columns H (ι → ℕ)) (Q : Op H) :
    ‖workingZeroCompression D Q‖ ≤ ‖Q‖ := by
  let J := (D.V 0).toContinuousLinearMap
  have hJ : ‖J.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (D.V 0).norm_toContinuousLinearMap_le
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖J.adjoint (Q (D.V 0 v))‖ ≤ ‖Q‖ * ‖v‖
  refine (J.adjoint.le_of_opNorm_le hJ _).trans ?_
  rw [one_mul, ← (D.V 0).norm_map v]
  exact Q.le_opNorm _

/-- On each occupied column the error of replacing the operator by the lifted
zero-column compression is exactly its matrix-unit commutator on the zero column. -/
theorem workingSpectator_zeroCompression_error (D : Columns H (ι → ℕ)) (Q : Op H)
    (b : ι → ℕ) (v : D.rem.E) :
    ‖Q (D.V b v) - workingSpectator D (workingZeroCompression D Q) (D.V b v)‖ =
      ‖(Q * matrixUnit D b 0 - matrixUnit D b 0 * Q) (D.V 0 v)‖ := by
  rw [workingSpectator_apply]
  change ‖Q (D.V b v) - D.V b ((D.V 0).toContinuousLinearMap.adjoint (Q (D.V 0 v)))‖ =
    ‖Q (D.V b ((D.V 0).toContinuousLinearMap.adjoint (D.V 0 v))) -
      D.V b ((D.V 0).toContinuousLinearMap.adjoint (Q (D.V 0 v)))‖
  rw [adjointIso]

end QG.Scalar.Measurements.Laboratory
