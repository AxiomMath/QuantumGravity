import QG.Scalar.Measurements.Stations.Recovery.StationFrameCorrect
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

/-! The full reader frame family with the selected correction in collecting. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open private zero_mem from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N} {L C : ℝ}
  {A : Slots P k} {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

/-- Supply the frame and corrected-axis clauses at each supported record,
using the same pilot, dates and compact read sources as collecting.
On unused records keep the same group's supported frame at zero. -/
theorem stationReaderFrames_corrected
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis)
    (date : Record → Row → ℝ) (σ : ℝ) (sources : RowSources A S T date σ)
    {M η ε : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hε : 0 < ε)
    (hSmall : ∀ i : Row, StationFrameCorrectionBounds ↥(A.layout.group i) M η ε) :
    let ideal (r : Record) (i : Row) (j : AxisIndex ↥(A.layout.group i)) :=
      held S P (T.estimate r) L (date r i) (A.rowSample (T.estimate r) j.1 j.2)
    let raw (r : Record) (i : Row) (j : AxisIndex ↥(A.layout.group i)) := (sources r i j.1 j.2).axis
    (∀ r ∈ T.records, ∀ i, Shift (fun j => ideal r i (j,false)) (fun j => ideal r i (j,true))) →
    (∀ r ∈ T.records, ∀ i j, normAmp (ideal r i j) ≤ M) →
    (∀ r ∈ T.records, ∀ i j,
      Amplitude (weightedAmp (ideal r i j) (fun p => Real.sqrt (b*L*‖p‖))) ∧
      normAmp (weightedAmp (ideal r i j) (fun p => Real.sqrt (b*L*‖p‖))) ≤ M) →
    (∀ r ∈ T.records, ∀ i j, axisError b L η (raw r i j) (ideal r i j)) →
    ∃ frame : Record → Row → OscFrame w A.layout.Ports,
      (∀ r ∉ T.records, ∀ i, frame r i = frame 0 i) ∧
      ∀ r ∈ T.records, ∀ i,
        corrected b L ε (ideal r i) (raw r i)
          (fun j => if j.2 then (frame r i).p j.1 else (frame r i).q j.1) := by
  intro ideal raw hShift hNorm hEnergy hData
  have hSupported (r : Record) (hr : r ∈ T.records) (i : Row) :
      ∃ F : OscFrame w A.layout.Ports, corrected b L ε (ideal r i) (raw r i)
        (fun j => if j.2 then F.p j.1 else F.q j.1) :=
    stationOscillatorFrame_correctedOn w a sectors basis hx (A.layout.group i) (ideal r i) (raw r i)
      hM hη hε (hShift r hr i) (hNorm r hr i) (hEnergy r hr i) (hData r hr i) (hSmall i)
  let frame (r : Record) (i : Row) : OscFrame w A.layout.Ports :=
    if hr : r ∈ T.records then (hSupported r hr i).choose else (hSupported 0 (zero_mem T) i).choose
  refine ⟨frame,fun r hr i => ?_,fun r hr i => ?_⟩
  · simp only [frame,dite_eq_right hr,dite_eq_left (zero_mem T)]
  · simpa only [frame, dite_eq_left hr] using (hSupported r hr i).choose_spec

end QG.Scalar.Measurements.Stations
