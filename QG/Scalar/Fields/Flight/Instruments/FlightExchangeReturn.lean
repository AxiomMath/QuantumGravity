import QG.Scalar.Fields.Flight.Instruments.FlightFrameColumns
import QG.Scalar.Laboratory.Controls.LabOccupationGate
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.Measurements.Stations.Writing.StationProgramWait

/-! Transport the programmed exchange through the common equipment split. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Approximation Recognition Witness Spectral
open Canonical.StationFlags QG.Scalar.Measurements.Stations
open QG.Scalar.Integration (splitUnitary_pair)
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Matching the physical number frames gives a new return with exactly
the same pulled-back programmed cut when the nominal slot agrees. -/
theorem flight_exchange_return {ι Key Group Slot : Type} [Fintype ι] [Fintype Key]
    [Fintype Group] [Fintype Slot] {c : Constants} {x : Realized c} {w : Field x}
    (a : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S basis)
    {key : Group → Key} {D D' : StationBatteryData Group Slot}
    {l l' : ℝ} {hl : 0 < l} {hl' : 0 < l'}
    {T T' : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}
    (X : StationBatteryExchange x D key hl T I i cap)
    (X' : StationBatteryExchange x D' key hl' T' I i cap)
    (hn : D.nominal i = D'.nominal i) (out : Slot)
    {g : AxisIndex ↥I → Amp}
    (R : Return (stationBatteryApparatus (ι := ι) x D key hl) T I (fun _ => g)) :
    ∃ R' : Return (stationBatteryApparatus (ι := ι) x D' key hl') T' I (fun _ => g),
      pullOp R.identify (X.program out) = pullOp R'.identify (X'.program out) := by
  obtain ⟨U, hAxes, V, hColumns⟩ := flight_frame_columns a S basis hx T T'
  let lab := stationBatteryApparatus (ι := ι) x D key hl
  let J := lab.split
  let W := stationPrefixIdleLift J U
  have hW (v : x.H.E) (b : lab.equipment.E) : W (J.pair v b) = J.pair (U v) b :=
    splitUnitary_pair J U (LinearIsometryEquiv.refl ℂ _) v b
  have hPull (A : Op lab.H) :
      pullOp (R.identify.trans W) A = pullOp R.identify (pullOp W A) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hEquipment (B : Op lab.equipment) :
      pullOp W (J.right.pull B) = J.right.pull B := by
    apply onTotal (pairTotal J)
    rintro ⟨v, b⟩
    change W.symm (J.right.pull B (W (J.pair v b))) = J.right.pull B (J.pair v b)
    apply W.symm_apply_eq.mpr
    rw [hW, J.second, J.second, hW]
  have hReturnAxis (j : AxisIndex ↥I) (t : ℝ) :
      pullOp W (J.left.pull (unitaryOp (w.W (t • axis T' (j.1.val, j.2))))) =
        J.left.pull (unitaryOp (w.W (t • axis T (j.1.val, j.2)))) := by
    apply onTotal (pairTotal J)
    rintro ⟨v, b⟩
    change W.symm (J.left.pull _ (W (J.pair v b))) = J.left.pull _ (J.pair v b)
    apply W.symm_apply_eq.mpr
    rw [hW, J.first, J.first, hW]
    exact congrArg (fun z => J.pair z b) (hAxes (j.1.val, j.2) t v)
  let R' : Return (stationBatteryApparatus (ι := ι) x D' key hl') T' I (fun _ => g) :=
    { identify := R.identify.trans W
      equipment := fun B => by
        change pullOp (R.identify.trans W) (J.right.pull B) = J.right.pull B
        rw [hPull, hEquipment]
        exact R.equipment B
      axes := fun j t => by
        change pullOp (R.identify.trans W)
          (J.left.pull (unitaryOp (w.W (t • axis T' (j.1.val, j.2))))) = _
        rw [hPull, hReturnAxis]
        exact R.axes j t }
  have hProgram : pullOp W (X'.program out) = X.program out := by
    let b := stationEquipmentBasis ι Key Group Slot
    apply onTotal (pair_total_of_total J (QG.Scalar.Laboratory.labColumnTotal T.toColumns) (basisTotal b))
    rintro ⟨⟨n, v⟩, p⟩
    change W.symm (X'.program out (W (J.pair (T.V n v) (b p)))) =
      X.program out (J.pair (T.V n v) (b p))
    apply W.symm_apply_eq.mpr
    rw [hW, hColumns]
    simp only [StationBatteryExchange.program]
    rw [stationBatteryRetunedCut_basis X', stationBatteryRetunedCut_basis X]
    split
    · rw [stationBatteryRetunedSharp_basis X', stationBatteryRetunedSharp_basis X,
        hW, hColumns, hn]
    · exact (map_zero W).symm
  refine ⟨R', ?_⟩
  change pullOp R.identify (X.program out) = pullOp (R.identify.trans W) (X'.program out)
  rw [hPull, hProgram]

end QG.Scalar.Fields
