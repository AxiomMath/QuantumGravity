import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderFold
import QG.Scalar.Measurements.Stations.Readout.StationReader
import QG.Scalar.Measurements.Stations.Writing.StationWriterMeans

/-! Install the reader's flag levels from the numerical prediction on the
reference geometry and retain the reference central coordinates. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ}
    {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}

local notation "Row" => QG.Canonical.StationRows.Group k A.layout.rows

variable (ref : Reader w S A T) (W : ∀ θ : P.box, Writer w S P A E θ L C)

/-- The signed drop of the reference means uses the writer at the fitted
record and the same enabled chronology before the tested reader. -/
def stationReferenceReaderGap (M : Mask) (r : Record) (i : Row) : ℝ :=
  if hr : r ∈ T.records then
    let l := stationEarlier ref M r hr i
    stationPredictionReaderMean ref (W (T.estimate r)) r i l -
      stationPredictionReaderMean ref (W (T.estimate r)) r i (l ++ [i])
  else 0

theorem stationReferenceReaderGap_mem (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) :
    stationReferenceReaderGap ref W M r i =
      stationPredictionReaderMean ref (W (T.estimate r)) r i (stationEarlier ref M r hr i) -
        stationPredictionReaderMean ref (W (T.estimate r)) r i (stationEarlier ref M r hr i ++ [i]) := by
  rw [stationReferenceReaderGap, dite_eq_left hr]

variable (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (e₀ : ℝ) (he : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap ref W M r i ≤ e₀)

local notation "Charge" => readerBatteryData T.records e₀ he (stationReferenceReaderGap ref W) bound

/-- The reference supplies the geometry and the central coordinates.
The new battery is charged with the signed prediction from that geometry. -/
def stationCalibratedReader : Reader w S A T := by
  let lab := stationBatteryApparatus (ι := A.layout.Ports) x (Charge) (stationReaderFlagKey A.layout) hL
  let Q r i := stationInstallCentral (ref.quadratic r i) lab
  let R r i := Classical.choice (stationReturn_exists a sectors basis hx lab S
    (P.z (T.estimate r).val) hL (ref.date r i) (ref.frame r i) (A.layout.group i))
  exact stationReader A T hL e₀ he (stationReferenceReaderGap ref W) bound
    ref.pulseLaw ref.cell ref.date ref.place ref.allow ref.frame ref.sources ref.approximationError
    (fun r hr i => (ref.setup r hr i).1)
    (fun r hr i => (ref.setup r hr i).2.1)
    (fun r hr i => (ref.setup r hr i).2.2.1) Q R

local notation "Installed" => stationCalibratedReader ref W a sectors basis hx hL e₀ he bound

theorem stationCalibratedReader_geometry :
    (Installed).σ = ref.σ ∧ (Installed).h = ref.h ∧ (Installed).cell = ref.cell ∧
      (Installed).date = ref.date ∧ (Installed).frame = ref.frame ∧
      (Installed).allow = ref.allow ∧ (Installed).approximationError = ref.approximationError ∧
      (Installed).sources = ref.sources :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stationCalibratedReader_earlier (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) :
    stationEarlier (Installed) M r hr i = stationEarlier ref M r hr i := rfl

theorem stationCalibratedReader_mean (r : Record) (i : Row) (l : List Row) :
    stationPredictionReaderMean (Installed) (W (T.estimate r)) r i l =
      stationPredictionReaderMean ref (W (T.estimate r)) r i l := rfl

theorem stationCalibratedReader_incoming (i : Row) :
    ((Installed).battery i).incomingEnergy = e₀ := rfl

theorem stationCalibratedReader_outgoing (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) :
    ((Installed).retune M r i).out.energy = e₀ - stationReferenceReaderGap ref W M r i := by
  change (Charge).level i false (stationReaderExit T.records M r) = _
  rw [stationReaderExit, dite_eq_left hr]
  rfl

end QG.Scalar.Measurements.Stations
