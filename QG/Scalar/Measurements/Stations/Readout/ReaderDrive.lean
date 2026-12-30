import QG.Scalar.Measurements.Stations.Writing.WriterDrive
import QG.Scalar.Measurements.Survey.Apparatus.NativeReaderWork

/-! Positivity of every actual masked reader drive. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations QG.Recognition QG.Witness
open QG.ScalarModel.Stations (Record envelope)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}

private theorem reader_offset_nonnegative (D : Reader w S A T) (M : Mask)
    (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows) :
    0 ≤ 1 + D.programV M r i := by
  let U := (D.retune M r i).tune.symm
  have hCut := (D.setup r hr i).2.2.2
  have hOffset := exchange_offset_nonnegative (D.V r i) hCut.1 hCut.2.1
  have hPull : pullOp U (1 + D.V r i) = 1 + pullOp U (D.V r i) := by
    rw [← rotationPull, map_add, (rotation U).total, rotationPull]
  rw [(D.retune M r i).cutLaw]
  change 0 ≤ 1 + pullOp U (D.V r i)
  have hAdj : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  rw [← hPull, pullOp, ← hAdj]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hOffset).adjoint_conj (unitaryOp U))

/-- The reader pulse multiplies the retuned positive offset on each enabled row. -/
theorem receiverDrive_nonnegative (D : Reader w S A T) (hL : 0 < L) (M : Mask)
    (r : Record) (hr : r ∈ T.records) (t : ℝ) : 0 ≤ receiveDrive D M r t := by
  unfold receiveDrive authorizedSwitch
  apply Finset.sum_nonneg
  intro i _
  split
  · unfold envelope
    split
    · exact smul_nonneg (mul_nonneg (div_nonneg c.quantum.le hL.le)
        (D.pulseLaw.2.2.2.2.1 _)) (reader_offset_nonnegative D M r hr i)
    · exact le_rfl
  · exact le_rfl

end QG.Scalar.Measurements.Stations
