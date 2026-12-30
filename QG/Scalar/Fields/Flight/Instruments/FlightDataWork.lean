import QG.Scalar.Fields.Flight.Instruments.FlightDataRun
import QG.Scalar.Fields.Flight.Instruments.FlightSwitchMotion
import QG.Scalar.Fields.Flight.Instruments.FlightWorkColumn
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct
import QG.Scalar.Measurements.Stations.Writing.StationOrdinaryCommand

/-! Work comparison for the physical data run and the summed ordinary solution. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Witness
open QG.ScalarModel.Stations (envelope)
open QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_data_work {c : Constants} {x : Realized c} (w : Field x) (z : Label)
    (lab : Apparatus x) {K Y : Hilbert} (J : Split lab.H K Y)
    {l a b σ : ℝ} (hl : 0 < l) (hab : a ≤ b)
    {ι : Type} [Fintype ι] {h : ℝ → ℝ} (hp : pulse h σ)
    (t : ι → ℝ) (V : ι → Op lab.H) (enabled : ι → Prop) (U : ℝ → Unitary lab.H lab.H)
    (he : Evolved lab (fun s => ∑ i, if enabled i then
      envelope c l (t i) σ h (1 + V i) s else 0) (l*a) (l*b) U)
    (R : ι → ℝ → Unitary lab.H lab.H) (W : ℝ → Unitary Y Y)
    (hw : StationSolution (fun s => ∑ i, J.left.pull
      (stationOrdinaryCommand lab l a (t i) h (V i) (R i) (enabled i) s)) a W)
    (hV : ∀ i, enabled i → ‖V i‖ ≤ 1)
    (hR : ∀ i, enabled i → ∀ v, ContinuousOn (fun s => pullOp (R i s) (V i) v) (Icc a b))
    {B ε : ℝ} (hB : StationPulseBounds h σ B) (hε : 0 ≤ ε) (v : Y.E) :
    let P := flightDataRun w z lab J l a U
    let X := fun i s => flightDrivenCut w (lab := lab) J z (V i) l a s
    let Z := fun i s => J.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp (R i s) (V i)))
    ∀ d ∈ Icc a b,
      (∀ i, enabled i → ∀ s ∈ Icc a d, s-t i ∈ tsupport h →
        ‖P s v - W s v‖ ≤ ε ∧ ‖X i s (W s v) - Z i s (W s v)‖ ≤ ε ∧
        let y := pullOp (W s) (Z i s) v
        ‖P s y - W s y‖ ≤ ε) →
      ‖flightPulseDrift (Y := Y) h t enabled a d (fun i s => pullOp (P s) (X i s) v) -
        flightPulseDrift (Y := Y) h t enabled a d (fun i s => pullOp (W s) (Z i s) v)‖ ≤
      (Fintype.card ι : ℝ) * (2 * (B/σ) * (3 * ε)) := by
  intro P X Z d hd hDiff
  have hStop : Icc a d ⊆ Icc a b := Icc_subset_Icc_right hd.2
  obtain ⟨_, hPhysical, _⟩ := flight_data_run w z lab J hl hab hp t V enabled U he
  have hOrdinary (u : Y.E) : Continuous (fun s => W s u) :=
    continuous_iff_continuousAt.mpr fun s => (hw.2 s u).continuousAt
  refine flight_work_drift (Y := Y) hp hB hd.1 hε t enabled P W X Z v
    (fun u => (hPhysical u).mono hStop) (fun u => (hOrdinary u).continuousOn) ?_ ?_ hDiff
  · intro i hi
    refine ⟨?_, fun u => (flight_driven_motion w lab J z (V i) l a u).continuousOn⟩
    intro s
    let E := stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s)))
    change ‖J.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp E (V i)))‖ ≤ 1
    exact (pullNorm J.left.toOperation _).trans
      ((stationPullNorm _ _).trans ((stationPullNorm _ _).trans (hV i hi)))
  · intro i hi
    have hInner (s : ℝ) : ‖pullOp (R i s) (V i)‖ ≤ 1 :=
      (stationPullNorm _ _).trans (hV i hi)
    refine ⟨?_, flight_waited_motion lab J l a (fun s => pullOp (R i s) (V i)) hInner
      (fun u => (hR i hi u).mono hStop)⟩
    intro s
    exact (pullNorm J.left.toOperation _).trans ((stationPullNorm _ _).trans (hInner s))

end QG.Scalar.Fields
