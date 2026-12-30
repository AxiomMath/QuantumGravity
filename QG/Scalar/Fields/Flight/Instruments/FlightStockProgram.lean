import QG.Scalar.Measurements.Stations.Writing.StationProgramWait

/-! A lab cut installed from the actual finite battery table, with the
common equipment embedding used in the ordinary product. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Shares QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
    {c : Constants} {x : Realized c}

variable {w : Field x} {K Y : Hilbert} {l : ℝ}

/-- The stock fixes the equipment leg. Tables, retunings and auxiliary
idle legs can vary independently of the common split. -/
inductive FlightStockProgram (key : Group → Key) (T : OscFrame w ι)
    (I : Finset ι) (i : Group) (cap : ℕ)
    (equip : Op (StationEquipment ι Key Group Slot) → Op Y) (hl : 0 < l) :
    (lab : Apparatus x) → Split lab.H K Y → Op lab.H → Prop where
  | install (D : StationBatteryData Group Slot)
      (X : StationBatteryExchange x D key hl T I i cap) (out : Slot)
      (J : Split (stationBatteryApparatus (ι := ι) x D key hl).H K Y)
      (h : ∀ B, equip B = J.left.pull
        ((stationBatteryApparatus (ι := ι) x D key hl).split.right.pull B)) :
      FlightStockProgram key T I i cap equip hl
        (stationBatteryApparatus (ι := ι) x D key hl) J (X.program out)

end QG.Scalar.Fields
