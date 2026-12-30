import QG.Scalar.Measurements.Stations.Writing.StationCopyChange
import QG.Scalar.Measurements.Stations.Writing.StationCopyProgram
import QG.Scalar.Measurements.Stations.Writing.StationCopySharp
import QG.Scalar.Measurements.Stations.Writing.StationFlagProgram
import QG.Scalar.Measurements.Stations.Writing.StationProgramWait

/-! Locality of the complete programmed exchange on the returned axes
and the installed equipment algebra. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Canonical.StationFlags QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A test commuting with the returned Weyl lines and the full equipment
algebra commutes with the returned programmed cut. -/
theorem flight_program_on {ι Key Group Slot : Type} [Fintype ι] [Fintype Key]
    [Fintype Group] [Fintype Slot] {c : Constants} {x : Realized c} {w : Field x}
    {key : Group → Key} (hk : Function.Injective key) {D : StationBatteryData Group Slot}
    {l : ℝ} {hl : 0 < l} {T : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}
    (X : StationBatteryExchange x D key hl T I i cap) (out : Slot)
    {g : AxisIndex ↥I → Amp}
    (R : Return (stationBatteryApparatus (ι := ι) x D key hl) T I (fun _ => g)) :
    let lab := stationBatteryApparatus (ι := ι) x D key hl
    StationMatrixOn lab.split g (pullOp R.identify (X.program out)) := by
  intro lab B hb hw
  let e := stationEquipmentBasis ι Key Group Slot ((0, fun _ => true), D.nominal)
  have he : ‖e‖ = 1 := (stationEquipmentBasis ι Key Group Slot).orthonormal.1 _
  exact stationCopyProgram (stationBatteryProgram X hk out) R B hb
    (stationCopySharp R X.sharpSpec e he cap X.cut X.cutSpec B hb hw)

end QG.Scalar.Fields
