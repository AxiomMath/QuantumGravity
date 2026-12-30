import QG.Scalar.Fields.Flight.Instruments.FlightStockCompact
import QG.Scalar.Fields.Flight.Instruments.FlightPilotOperators
import QG.Scalar.Fields.Flight.Instruments.FlightSwitchRun
import QG.Scalar.Measurements.Stations.Readout.StationReader

/-! A cut returned at the true date belongs to the common equipment
family of its group, including retuning and free battery motion. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationSources Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

theorem flight_stock_date
    {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
    {key : Group → Key} {I : Finset ι} {i : Group} {cap : ℕ}
    {K H Y : Hilbert} {Q : Split x.H K Y}
    {equip : Op (StationEquipment ι Key Group Slot) → Op Y}
    {l : ℝ} {hl : 0 < l} {T : OscFrame w ι} {lab : Apparatus x}
    {J : Split lab.H H Y} {O : Op lab.H}
    (hQ : ∀ A, Q.left.pull A = J.left.pull (lab.split.left.pull A))
    (h : FlightStockProgram key T I i cap equip hl lab J O)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (β : ↥(Metric.closedBall p B.r)) (t u : ℝ) {s : ℝ} (hs : s ∈ Icc (-τ) τ)
    {D : Set Amp} (hD : ∀ j : AxisIndex ↥I, dilate l⁻¹ (axis T (j.1.val,j.2)) ∈ D) :
    stationWaitedCut J (stationDateReturn a F basis hx lab S (B.z β.val) hl t T I s) O l u s ∈
      flightStockOperators w key I i cap Q equip (flightReturnedAxes S B D) := by
  refine flight_stock_mem w key I i cap Q equip hl T lab J O hQ h
    (g := returnedGroup w S (B.z β.val) l t T I (s-t)) _ ?_ ?_ u s
  · simpa only [returnedGroup, add_zero, add_sub_cancel] using
      stationReturnedGroup_shift S (B.z β.val) hl s T I
  · intro j
    refine ⟨(β,⟨s,hs⟩),_,hD j,?_⟩
    simp only [returnedGroup,add_sub_cancel]

end QG.Scalar.Fields
