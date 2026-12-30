import QG.Scalar.Fields.Flight.Instruments.FlightWriterCut
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel
import QG.Scalar.Measurements.Stations.Writing.StationCopyBattery

/-! Strong motion of the ordinary and physical switch rows on the common split. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Scalar.Measurements.Stations
open QG.Scalar.Scattering (tendsto_apply_of_uniform_bound)
open private splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false

private theorem flight_pull_continuousOn {H : Hilbert}
    (U : ℝ → Unitary H H) (hU : ∀ v, Continuous (fun s => U s v))
    (A : ℝ → Op H) {M : ℝ} (hM : ∀ s, ‖A s‖ ≤ M)
    {V : Set ℝ} (hA : ∀ v, ContinuousOn (fun s => A s v) V) :
    ∀ v, ContinuousOn (fun s => pullOp (U s) (A s) v) V := by
  intro v s hs
  have hAt (u : H.E) : Tendsto (fun r => U r u) (𝓝[V] s) (𝓝 (U s u)) :=
    (hU u).continuousAt.continuousWithinAt
  exact unitary_tendsto_apply (tendsto_unitary_symm_apply hAt)
    (tendsto_apply_of_uniform_bound hM (hAt v) (hA (U s v) s hs))

/-- The battery wait and spectator lift preserve strong continuity on the supplied time set. -/
theorem flight_waited_motion {c : Constants} {x : Realized c}
    (lab : Apparatus x) {K Y : Hilbert} (J : Split lab.H K Y)
    (l a : ℝ) (A : ℝ → Op lab.H) {M : ℝ} (hM : ∀ s, ‖A s‖ ≤ M)
    {V : Set ℝ} (h : ∀ v, ContinuousOn (fun s => A s v) V) :
    ∀ v, ContinuousOn (fun s => J.left.pull (pullOp (stationCopyBattery lab l a s) (A s)) v) V := by
  intro v s hs
  let B := stationCopyBattery lab l a
  have hPull := flight_pull_continuousOn B (stationCopyBattery_continuous lab l a) A hM h
  exact splitLeft_strong J (fun r => (stationPullNorm (B r) (A r)).trans (hM r))
    (fun u => hPull u s hs) v

/-- The literal driven cut moves strongly continuously on the whole real clock. -/
theorem flight_driven_motion {c : Constants} {x : Realized c}
    (w : Field x) (lab : Apparatus x) {K Y : Hilbert} (J : Split lab.H K Y)
    (z : Label) (A : Op lab.H) (l a : ℝ) :
    ∀ v, Continuous (fun s => flightDrivenCut w (lab := lab) J z A l a s v) := by
  let U (s : ℝ) := (entrance w z l).trans (x.wait (l*s))
  let E (s : ℝ) := stationPrefixIdleLift lab.split (U s)
  have hU (u : x.H.E) : Continuous (fun s => U s u) :=
    (marked_wait_strong x (entrance w z l u)).comp (continuous_const.mul continuous_id)
  have hE (u : lab.H.E) : Continuous (fun s => E s u) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    change Tendsto (fun r => unitaryOp (E r) u) (𝓝 s) (𝓝 (unitaryOp (E s) u))
    simpa only [E, stationPrefixIdleLift_op] using
      splitLeft_strong lab.split (A := fun r => unitaryOp (U r)) (T := unitaryOp (U s))
        (fun r => stationUnitaryNorm (U r)) (fun v => (hU v).continuousAt) u
  let Q (s : ℝ) := pullOp (E s) A
  have hQ : ∀ u, ContinuousOn (fun s => Q s u) univ :=
    flight_pull_continuousOn E hE (fun _ => A) (M := ‖A‖) (fun _ => le_rfl)
      (fun _ => continuousOn_const)
  intro v
  exact continuousOn_univ.mp
    (flight_waited_motion lab J l a Q (fun s => stationPullNorm (E s) A) hQ v)

end QG.Scalar.Fields
