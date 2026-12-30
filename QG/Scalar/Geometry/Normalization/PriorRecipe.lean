import QG.Scalar.Geometry.Normalization.OrderedCalibration

/-! Install the frozen calibration recipe at the certified prior on both
configurations of the same factor family. -/

noncomputable section
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel Witness Boson

namespace RawCalibrationRow

/-- Admit a bounded spectral event on the specified raw read space. The
actual prepared stock may have been given in the other raw coordinate system. -/
def projection {H : Hilbert} {X : Type} [MeasurableSpace X]
    (stockCoordinates observeCoordinates : CalibrationCoordinates)
    (stock : List ℝ → State H) (A : List ℝ → ScalarModel.Spectral H X)
    (event : List ℝ → Set X) (hevent : ∀ r, MeasurableSet (event r))
    (target : List ℝ → ℝ) (tol : ℝ) (htol : 0 ≤ tol) : RawCalibrationRow H where
  stockCoordinates := stockCoordinates
  observeCoordinates := observeCoordinates
  row := ⟨stock, fun r => (A r).P (event r), fun r => (A r).symm _ (hevent r), target, tol, htol⟩

/-- A spectral event reading is its probability on the actual raw stock
moved into the observation coordinates. -/
theorem installed_projection_value {H : Hilbert} {X : Type} [MeasurableSpace X]
    (m : Identification H) (stockCoordinates observeCoordinates : CalibrationCoordinates)
    (stock : List ℝ → State H) (A : List ℝ → ScalarModel.Spectral H X)
    (event : List ℝ → Set X) (hevent : ∀ r, MeasurableSet (event r))
    (target : List ℝ → ℝ) (tol : ℝ) (htol : 0 ≤ tol) (r : List ℝ) :
    let row := projection stockCoordinates observeCoordinates stock A event hevent target tol htol
    let U := (stockCoordinates.toPhysical m).trans (observeCoordinates.toPhysical m).symm
    QG.Scalar.Integration.CalibrationRow.value (row.installed m) r =
      (stateLaw (inFrame U (stock r)) (A r)).real (event r) := by
  intro row U
  rw [row.installed_value m r]
  change ((stock r).read (pullOp U ((A r).P (event r)))).re = _
  rw [← pushed U (stock r) _, readProjection _ _ (hevent r), Complex.ofReal_re]

end RawCalibrationRow

inductive CalibrationFit
  | final
  | stopped

/-- The two lists are specified on the raw stocks before any operating
slot or reading is supplied. The realized maps come from the same factors. -/
structure PriorRecipe (c : Constants) where
  factors : FactorFamily (elementaryBoundary c)
  final : List (RawCalibrationRow completedHilbert)
  stopped : List (RawCalibrationRow completedHilbert)

/-- Freeze the physical factors and both ordered lists at the complete prior. -/
def calibrationData {c : Constants} (F : FactorFamily (elementaryBoundary c))
    (final stopped : List (RawCalibrationRow completedHilbert)) : PriorRecipe c :=
  ⟨F, final, stopped⟩

namespace PriorRecipe

variable {c : Constants} (R : PriorRecipe c)

/-- Both fits use the certified epoch, including its entire annular exhaustion. -/
def reference (_ : PriorRecipe c) : ScalarModel.BH.Composite.Prior := QG.Scalar.Geometry.prior

theorem reference_complete : ScalarModel.BH.Composite.complete R.reference := QG.Scalar.Geometry.complete

def identification : CalibrationFit → Identification completedHilbert
  | .final => R.factors.maps
  | .stopped => R.factors.stopMaps

def rows : CalibrationFit → List (RawCalibrationRow completedHilbert)
  | .final => R.final
  | .stopped => R.stopped

def installedRows (s : CalibrationFit) : List (CalibrationRow completedHilbert) :=
  (R.rows s).map (RawCalibrationRow.installed (R.identification s))

def rawRows (s : CalibrationFit) : List (CalibrationRow completedHilbert) :=
  (R.rows s).map (RawCalibrationRow.onRawStock (R.identification s))

def readings (s : CalibrationFit) : List ℝ := QG.Scalar.Integration.orderedReadings (R.rawRows s) []

def tests (s : CalibrationFit) : Prop := QG.Scalar.Integration.orderedTests (R.rawRows s) []

theorem fits (s : CalibrationFit) (h : R.tests s) :
    Fits (R.installedRows s) [] (R.readings s) := by
  apply (installed_fits_iff (R.identification s) (R.rows s) [] _).mpr
  exact (QG.Scalar.Integration.fits_iff_ordered ..).mpr ⟨rfl, h⟩

/-- The installed list's row uses the exact measured prefix of the same
side, and its interval follows from that side's reached tests. -/
theorem row_at (s : CalibrationFit) (i : ℕ) {raw : RawCalibrationRow completedHilbert}
    (hrow : (R.rows s)[i]? = some raw) :
    let past := (R.readings s).take i
    let v := QG.Scalar.Integration.CalibrationRow.value (raw.installed (R.identification s)) past
    (R.readings s)[i]? = some v ∧
      (R.tests s → |v - raw.row.target past| ≤ raw.row.tolerance) := by
  have hraw : (R.rawRows s)[i]? = some (raw.onRawStock (R.identification s)) := by
    simp only [rawRows, List.getElem?_map, hrow, Option.map_some]
  simpa only [readings, tests, List.nil_append, RawCalibrationRow.installed_value,
    RawCalibrationRow.onRawStock] using
    ordered_prefix_at (R.rawRows s) [] i hraw

/-- Supply the comparison and availability independently for each fit. Its
selected readings are determined by the same raw calibration recursion. -/
def operating (s : CalibrationFit) (comparison : Comparison completedHilbert)
    (inject : ∀ d v, comparison.inject d v = v)
    (phase : ∀ d t v, comparison.phaseShift d t v = v)
    (available : Request completedHilbert → Bool) (h : R.tests s) : OperatingData completedHilbert :=
  QG.Scalar.Integration.operatingData comparison inject phase (R.installedRows s)
    ((installed_ordered (R.identification s) (R.rows s) []).2.mpr h) available

theorem operating_readings (s : CalibrationFit) (comparison : Comparison completedHilbert)
    (inject : ∀ d v, comparison.inject d v = v)
    (phase : ∀ d t v, comparison.phaseShift d t v = v)
    (available : Request completedHilbert → Bool) (h : R.tests s) :
    (R.operating s comparison inject phase available h).readings = R.readings s :=
  (installed_ordered (R.identification s) (R.rows s) []).1

/-- The actual registered realizations retain both ordered prescriptions,
readings and the selected field maps. -/
theorem registered_readings {P : QG.Approximation.WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan R.factors.finalLaws P m) (q : CutPlan R.factors.stopLaws P k)
    (O : (s : CalibrationFit) → Comparison completedHilbert)
    (inject : ∀ s d v, (O s).inject d v = v)
    (phase : ∀ s d t v, (O s).phaseShift d t v = v)
    (available : CalibrationFit → Request completedHilbert → Bool)
    (h : ∀ s, R.tests s) :
    let o (s : CalibrationFit) := R.operating s (O s) (inject s) (phase s) (available s) (h s)
    let x := QG.Scalar.Integration.finalCut R.factors p (o .final)
    let y := QG.Scalar.Integration.stoppedCut R.factors q (o .stopped)
    x.θ.calibrate = R.installedRows .final ∧ x.Q.readings = R.readings .final ∧
      y.θ.calibrate = R.installedRows .stopped ∧ y.Q.readings = R.readings .stopped ∧
      x.θ.identify = R.identification .final ∧ y.θ.identify = R.identification .stopped := by
  exact ⟨rfl, R.operating_readings .final (O .final) (inject .final) (phase .final)
    (available .final) (h .final), rfl,
    R.operating_readings .stopped (O .stopped) (inject .stopped) (phase .stopped)
      (available .stopped) (h .stopped), rfl, rfl⟩

end PriorRecipe
end QG.Scalar.Geometry
