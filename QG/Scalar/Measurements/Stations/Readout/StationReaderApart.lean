import QG.Scalar.Measurements.Stations.Readout.StationCalibratedReader
import QG.Scalar.Measurements.Stations.Writing.StationProgramEntries
import QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

open private stationReaderGroups_disjoint from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ}
    {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}

/-- Distinct reader groups have separate equipment tests across masks, records and times. -/
def StationReaderApart {A : Slots P k} {T : PilotPlan w P N L C}
    (D : Reader w S A T) : Prop :=
  ∀ (mask mask' : Mask) (r r' : Record) (i j : StationRows.Group k A.layout.rows),
    i ≠ j → ∀ s t,
    StationEquipmentApart D.lab.split
      (pullOp (stationCopyBattery D.lab L T.finish s) (D.programV mask r i))
      (pullOp (stationCopyBattery D.lab L T.finish t) (D.programV mask' r' j))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The reference gap charge and installed exits retain the separation of the group exchanges. -/
theorem stationCalibratedReader_apart (ref : Reader w S A T)
    (W : ∀ θ : P.box, Writer w S P A E θ L C)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (e₀ : ℝ) (he : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap ref W M r i ≤ e₀) :
    StationReaderApart (stationCalibratedReader ref W a sectors basis hx hL e₀ he bound) := by
  intro mask mask' r r' i j hij s t
  let charge := readerBatteryData T.records e₀ he (stationReferenceReaderGap ref W) bound
  let key := stationReaderFlagKey A.layout
  let lab := stationBatteryApparatus (ι := A.layout.Ports) x charge key hL
  let exchange (r : Record) (i : QG.Canonical.StationRows.Group k A.layout.rows) :=
    stationBatteryExchange x charge key hL (ref.frame r i) (A.layout.group i) i ⌊C*k.cols⌋₊
  change StationEquipmentApart lab.split
    (pullOp (stationCopyBattery lab L T.finish s)
      ((exchange r i).program (stationReaderExit T.records mask r)))
    (pullOp (stationCopyBattery lab L T.finish t)
      ((exchange r' j).program (stationReaderExit T.records mask' r')))
  exact (exchange r i).apart (exchange r' j) (stationReaderFlagKey_injective A.layout) hij
    (stationReaderGroups_disjoint A hij) _ _ s T.finish t T.finish

end QG.Scalar.Measurements.Stations
