import QG.Scalar.Geometry.Normalization.RealBlocks
import QG.Scalar.Integration.Operations.Operating
import QG.Scalar.Integration.Registered
import QG.Witness.Frames

/-! Assemble ordered calibration in the two actual fits from the frozen
raw stocks and observables. Stocks and observables may use different raw
coordinates, and every row is evaluated at the prefix already read. -/

noncomputable section

namespace QG.Scalar.Geometry
open ScalarModel Witness

/-- The field identification maps raw cut vectors into the realization.
The spectral identification maps in the opposite direction. -/
inductive CalibrationCoordinates
  | field
  | spectral

def CalibrationCoordinates.toPhysical {H : Hilbert} (m : Identification H) :
    CalibrationCoordinates → Unitary H H
  | .field => m.field
  | .spectral => m.spectral.symm

/-- Specify the prepared stock and the bounded self-adjoint observable
before evaluating the row. They are both indexed by the exact prefix. -/
structure RawCalibrationRow (H : Hilbert) where
  stockCoordinates : CalibrationCoordinates
  observeCoordinates : CalibrationCoordinates
  row : CalibrationRow H

private theorem selfAdjoint_pull {H : Hilbert} (U : Unitary H H) {T : Op H}
    (hT : IsSelfAdjoint T) : IsSelfAdjoint (pullOp U T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hT ⊢
  change (((unitaryOp U.symm).comp T).comp (unitaryOp U)).adjoint = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm,
    show (unitaryOp U.symm).adjoint = unitaryOp U from U.symm.adjoint_eq_symm,
    hT]
  rfl

private theorem pullOp_trans {H : Hilbert} (U V : Unitary H H) (T : Op H) :
    pullOp U (pullOp V T) = pullOp (U.trans V) T := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

namespace RawCalibrationRow

variable {H : Hilbert} (m : Identification H) (R : RawCalibrationRow H)

/-- The push of the declared normal stock and the conjugate of the declared
observable, retaining the raw target and tolerance verbatim. -/
def installed : CalibrationRow H where
  stock r := inFrame (R.stockCoordinates.toPhysical m) (R.row.stock r)
  observe r := pullOp (R.observeCoordinates.toPhysical m).symm (R.row.observe r)
  real r := selfAdjoint_pull _ (R.row.real r)
  target := R.row.target
  tolerance := R.row.tolerance
  nonnegative := R.row.nonnegative

/-- The same row evaluated before moving its stock out of its raw coordinates. -/
def onRawStock : CalibrationRow H where
  stock := R.row.stock
  observe r := pullOp ((R.stockCoordinates.toPhysical m).trans
    (R.observeCoordinates.toPhysical m).symm) (R.row.observe r)
  real r := selfAdjoint_pull _ (R.row.real r)
  target := R.row.target
  tolerance := R.row.tolerance
  nonnegative := R.row.nonnegative

/-- Equality of the full normal expectations, including mixed-coordinate rows. -/
theorem installed_read (r : List ℝ) :
    ((R.installed m).stock r).read ((R.installed m).observe r) =
      ((R.onRawStock m).stock r).read ((R.onRawStock m).observe r) := by
  unfold installed onRawStock
  rw [pushed (R.stockCoordinates.toPhysical m) (R.row.stock r) _, pullOp_trans]

theorem installed_value (r : List ℝ) :
    QG.Scalar.Integration.CalibrationRow.value (R.installed m) r = QG.Scalar.Integration.CalibrationRow.value (R.onRawStock m) r :=
  congrArg Complex.re (R.installed_read m r)

/-- A row whose raw stock and raw test are already in the same coordinates
has its original raw expectation. -/
theorem installed_value_sameCoordinates (h : R.stockCoordinates = R.observeCoordinates) (r : List ℝ) :
    QG.Scalar.Integration.CalibrationRow.value (R.installed m) r = QG.Scalar.Integration.CalibrationRow.value R.row r := by
  unfold QG.Scalar.Integration.CalibrationRow.value installed
  rw [pushed (R.stockCoordinates.toPhysical m) (R.row.stock r) _, h, cancelPull]

end RawCalibrationRow

section Lists

variable {H : Hilbert} (m : Identification H)

/-- Simultaneous equality of all readings and of the interval tests, for
any initial prefix. No subsequent stock is evaluated at a target value. -/
theorem installed_ordered (rows : List (RawCalibrationRow H)) (r : List ℝ) :
    QG.Scalar.Integration.orderedReadings (rows.map (RawCalibrationRow.installed m)) r =
      QG.Scalar.Integration.orderedReadings (rows.map (RawCalibrationRow.onRawStock m)) r ∧
    (QG.Scalar.Integration.orderedTests (rows.map (RawCalibrationRow.installed m)) r ↔
      QG.Scalar.Integration.orderedTests (rows.map (RawCalibrationRow.onRawStock m)) r) := by
  induction rows generalizing r with
  | nil => simp [QG.Scalar.Integration.orderedReadings, QG.Scalar.Integration.orderedTests]
  | cons R rows ih =>
    simp only [List.map_cons, QG.Scalar.Integration.orderedReadings, QG.Scalar.Integration.orderedTests, R.installed_value m r]
    exact ⟨congrArg (List.cons (QG.Scalar.Integration.CalibrationRow.value (R.onRawStock m) r)) (ih _).1,
      and_congr_right fun _ => (ih _).2⟩

/-- The witness `Fits` is invariant under the performed coordinate maps. -/
theorem installed_fits_iff (rows : List (RawCalibrationRow H)) (r y : List ℝ) :
    Fits (rows.map (RawCalibrationRow.installed m)) r y ↔
      Fits (rows.map (RawCalibrationRow.onRawStock m)) r y := by
  rw [QG.Scalar.Integration.fits_iff_ordered, QG.Scalar.Integration.fits_iff_ordered, (installed_ordered m rows r).1,
    (installed_ordered m rows r).2]

/-- At row `i` the accumulated stock prefix is exactly the initial prefix
followed by the first `i` measured values of this run. -/
theorem ordered_prefix_at (rows : List (CalibrationRow H)) (r : List ℝ)
    (i : ℕ) {row : CalibrationRow H} (hrow : rows[i]? = some row) :
    let past := r ++ (QG.Scalar.Integration.orderedReadings rows r).take i
    let v := QG.Scalar.Integration.CalibrationRow.value row past
    (QG.Scalar.Integration.orderedReadings rows r)[i]? = some v ∧
      (QG.Scalar.Integration.orderedTests rows r → |v - row.target past| ≤ row.tolerance) := by
  induction rows generalizing r i with
  | nil => simp at hrow
  | cons head tail ih =>
    cases i with
    | zero =>
      have heq : head = row := Option.some.inj hrow
      subst row
      simp only [QG.Scalar.Integration.orderedReadings, List.getElem?_cons_zero, List.take_zero, List.append_nil]
      exact ⟨trivial, fun ht => ht.1⟩
    | succ i =>
      change tail[i]? = some row at hrow
      let v := QG.Scalar.Integration.CalibrationRow.value head r
      obtain ⟨hv, ht⟩ := ih (r ++ [v]) i hrow
      have hprefix : r ++ (QG.Scalar.Integration.orderedReadings (head :: tail) r).take (i + 1) =
          (r ++ [v]) ++ (QG.Scalar.Integration.orderedReadings tail (r ++ [v])).take i := by
        simp only [QG.Scalar.Integration.orderedReadings, v, List.take_succ_cons, List.append_assoc, List.singleton_append]
      dsimp only
      rw [hprefix]
      exact ⟨hv, fun h => ht h.2⟩

end Lists

end QG.Scalar.Geometry
