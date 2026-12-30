import QG.Scalar.Fields.Flight.Instruments.FlightDataWork
import QG.Scalar.Fields.Flight.Instruments.FlightSwitchRun

/-! Work comparison for the physical writer and its ordinary returned command. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record groupAt envelope)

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

theorem flight_writer_work {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (W : Writer w S P A M θ l C) (β : P.box) (hl : 0 < l)
    (J : Split W.lab.H K Y) (U : ℝ → Unitary Y Y)
    (hu : StationSolution (fun s => ∑ i, J.left.pull
      (stationWriterCommand a F basis hx W β hl i s)) 0 U)
    {B ε : ℝ} (hp : StationPulseBounds W.h W.σ B) (hε : 0 ≤ ε) (v : Y.E) :
    let R := flightDataRun w (P.z β.val) W.lab J l 0 W.U
    let X := fun i s => flightDrivenCut w (lab := W.lab) J (P.z β.val) (W.V i) l 0 s
    let Z := flightWriterRef a F basis hx W β hl J
    let t := fun _ : Fin k.s => 2*W.σ
    ∀ d ∈ Icc 0 (3*W.σ),
      (∀ i, ∀ s ∈ Icc 0 d, s-t i ∈ tsupport W.h →
        ‖R s v - U s v‖ ≤ ε ∧ ‖X i s (U s v) - Z i s (U s v)‖ ≤ ε ∧
        let y := pullOp (U s) (Z i s) v
        ‖R s y - U s y‖ ≤ ε) →
      ‖flightPulseDrift (Y := Y) W.h t (fun _ => True) 0 d (fun i s => pullOp (R s) (X i s) v) -
        flightPulseDrift (Y := Y) W.h t (fun _ => True) 0 d (fun i s => pullOp (U s) (Z i s) v)‖ ≤
      (k.s : ℝ) * (2 * (B/W.σ) * (3 * ε)) := by
  intro R X Z t d hd hDiff
  have hPulse := W.length.2.2.1
  have hσ := hPulse.1
  have hab : 0 ≤ 3*W.σ := by positivity
  have he := flight_writer_evolved W (fun _ => True) (fun _ => trivial)
  let D (i : Fin k.s) (s : ℝ) :=
    stationDateReturn a F basis hx W.lab S (P.z β.val) hl (2*W.σ)
      W.T (groupAt k i none) s
  have hReturn (i : Fin k.s) (_ : True) (u : W.lab.H.E) :
      ContinuousOn (fun s => pullOp (D i s).identify (W.V i) u) (Icc 0 (3*W.σ)) :=
    (stationReturnContinuous hΦ β hl (2*W.σ) W.T (groupAt k i none) (W.V i) (D i)
      (fun s => stationWriterOn W i (D i s)) u).mono
        (Icc_subset_Icc_right W.length.2.2.2.le)
  have hWork := flight_data_work w (P.z β.val) W.lab J hl hab hPulse t
    W.V (fun _ => True) W.U he (fun i s => (D i s).identify) U hu
    (fun i _ => (W.cuts i).2.1) hReturn hp hε v
  simpa only [R, X, Z, D, flightWriterRef, stationWaitedCut, Fintype.card_fin] using
    hWork d hd (fun i _ => hDiff i)

end QG.Scalar.Fields
