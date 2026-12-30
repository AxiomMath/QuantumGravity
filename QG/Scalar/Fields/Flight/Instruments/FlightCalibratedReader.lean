import QG.Scalar.Fields.Flight.Instruments.FlightStockProgram
import QG.Scalar.Measurements.Stations.Readout.StationCalibratedReader

/-! The calibrated reader's program is installed on the same equipment
stock, with the actual retuned exit for the selected mask and record. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Shares ScalarModel.Null Boson Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ}
    {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}

/-- Record the actual programmed exit in the common stock embedding. -/
theorem flight_calibrated_reader_stock (ref : Reader w S A T)
    (W : ∀ θ : P.box, Writer w S P A E θ L C)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (e₀ : ℝ) (he : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap ref W M r i ≤ e₀) :
    let D := stationCalibratedReader ref W a sectors basis hx hL e₀ he bound
    ∀ {K Y : Hilbert} (J : Split D.lab.H K Y)
      (equip : Op (StationEquipment A.layout.Ports A.layout.Keys (Canonical.StationRows.Group k A.layout.rows) (StationReaderSlot T.records)) → Op Y),
      (∀ B, equip B = J.left.pull (D.lab.split.right.pull B)) →
      ∀ M r i, FlightStockProgram (stationReaderFlagKey A.layout) (D.frame r i) (A.layout.group i) i
        ⌊C*k.cols⌋₊ equip hL D.lab J (D.programV M r i) := by
  intro D K Y J equip hEquip M r i
  let charge := readerBatteryData T.records e₀ he (stationReferenceReaderGap ref W) bound
  let key := stationReaderFlagKey A.layout
  let X := stationBatteryExchange x charge key hL (ref.frame r i) (A.layout.group i) i ⌊C*k.cols⌋₊
  exact FlightStockProgram.install charge X (stationReaderExit T.records M r) J hEquip

end QG.Scalar.Fields
