import QG.Scalar.Fields.Flight.Instruments.FlightDataWork
import QG.Scalar.Fields.Flight.Instruments.FlightSwitchRun

/-! The work comparison for the authorized and retuned reader rows. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {b l C : ℝ}
  {H : Harmonics} {P : Prior e χ b H} {N : ℕ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {M : Code k C₅} {θ : P.box} {T : PilotPlan w P N l C}
  (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis) (hx : x.θ.boundary = a.boundary F basis)
  {K Y : Hilbert}

/-- Apply the stopped work estimate to the actual reader and to the grouped
ordinary commands with the same masked record, dates, and retuned cuts. -/
theorem flight_reader_work {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (D : Reader w S A T) (β : P.box) (hl : 0 < l)
    (J : Split D.lab.H K Y) (r : Record) (hr : r ∈ T.records) (mask : Mask)
    (U : ℝ → Unitary Y Y)
    (hu : StationSolution (fun s => ∑ i, J.left.pull
      (∑ j, stationReaderCommand a F basis hx D β hl r mask (i,j) s)) T.finish U)
    {B ε : ℝ} (hp : StationPulseBounds D.h D.σ B) (hε : 0 ≤ ε) (v : Y.E) :
    let R := flightDataRun w (P.z β.val) D.lab J l T.finish (D.U mask r)
    let X := fun i s => flightDrivenCut w (lab := D.lab) J (P.z β.val)
      (D.programV mask r i) l T.finish s
    let Z := flightReaderRef a F basis hx D β hl J r mask
    let enabled := rowEnabled T D.date D.allow mask r
    ∀ d ∈ Icc T.finish P.time,
      (∀ i, enabled i → ∀ s ∈ Icc T.finish d, s-D.date r i ∈ tsupport D.h →
        ‖R s v - U s v‖ ≤ ε ∧ ‖X i s (U s v) - Z i s (U s v)‖ ≤ ε ∧
        let y := pullOp (U s) (Z i s) v
        ‖R s y - U s y‖ ≤ ε) →
      ‖flightPulseDrift (Y := Y) D.h (D.date r) enabled T.finish d
          (fun i s => pullOp (R s) (X i s) v) -
        flightPulseDrift (Y := Y) D.h (D.date r) enabled T.finish d
          (fun i s => pullOp (U s) (Z i s) v)‖ ≤
      (Fintype.card (Canonical.StationRows.Group k A.layout.rows):ℝ) * (2 * (B/D.σ) * (3 * ε)) := by
  intro R X Z enabled
  have hSol : StationSolution (fun s => ∑ i, J.left.pull
      (stationReaderCommand a F basis hx D β hl r mask i s)) T.finish U := by
    simpa only [Canonical.StationRows.Group, Fintype.sum_prod_type, map_sum] using hu
  let ret (i : Canonical.StationRows.Group k A.layout.rows) :=
    stationDateReturn a F basis hx D.lab S (P.z β.val) hl (D.date r i)
      (D.frame r i) (A.layout.group i)
  have hFinish : 0 ≤ T.finish := (T.limits.1.trans (T.limits.2.2 0 r).1).trans
    ((T.arms 0 r).forward.le.trans (T.limits.2.2 0 r).2.1)
  have hCut (i : Canonical.StationRows.Group k A.layout.rows) (_ : enabled i) :
      ‖D.programV mask r i‖ ≤ 1 := by
    rw [(D.retune mask r i).cutLaw]
    exact (stationPullNorm _ _).trans (D.setup r hr i).2.2.2.2.1
  have hMotion (i : Canonical.StationRows.Group k A.layout.rows) (_ : enabled i)
      (u : D.lab.H.E) : ContinuousOn
        (fun s => pullOp (ret i s).identify (D.programV mask r i) u) (Icc T.finish P.time) :=
    (stationReturnContinuous hΦ β hl (D.date r i) (D.frame r i) (A.layout.group i)
      (D.programV mask r i) (ret i) (fun s => stationReaderOn D r hr i (ret i s) mask) u).mono
        (Icc_subset_Icc_left hFinish)
  exact flight_data_work w (P.z β.val) D.lab J hl T.limits.2.1.le D.pulseLaw
    (D.date r) (D.programV mask r) enabled (D.U mask r) (D.evolve mask r hr)
    (fun i s => (ret i s).identify) U hSol hCut hMotion hp hε v

end QG.Scalar.Fields
