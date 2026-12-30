import QG.Scalar.Fields.Flight.Instruments.FlightLabReturn
import QG.Scalar.Measurements.Stations.Writing.StationCopyControl

/-! Keep a single field leg on the common split even when the laboratory,
its battery and the remaining idle depend on the setting. -/

noncomputable section
namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Witness Recognition
open Canonical.StationFlags QG.Scalar.Measurements.Stations
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Conjugation by the lifted laboratory unitary takes place on the
original lab and leaves the full idle alone. -/
theorem flight_idle_pull {H K Y : Hilbert} (P : Split H K Y) (U : Unitary H H) (A : Op H) :
    pullOp (stationPrefixIdleLift P U) (P.left.pull A) = P.left.pull (pullOp U A) := by
  let V := stationPrefixIdleLift P U
  have hV : unitaryOp V = P.left.pull (unitaryOp U) := stationPrefixIdleLift_op P U
  have hi : unitaryOp V.symm = P.left.pull (unitaryOp U.symm) := by
    rw [← show (unitaryOp V).adjoint = unitaryOp V.symm from V.adjoint_eq_symm,
      hV,← pullAdjoint P.left.toOperation,
      show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  change unitaryOp V.symm * P.left.pull A * unitaryOp V = _
  rw [hi,hV,stationLeft_mul,stationLeft_mul]
  rfl

/-- The comparison fixes the entire common equipment algebra. Its
conjugation changes the tested ordinary rows into their physical values. -/
theorem flight_lab_lift {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {lab : Apparatus x} {T : OscFrame w ι} {I : Finset ι}
    {G : ℝ → AxisIndex ↥I → Amp} (R : Return lab T I G) (z : Label) (l s : ℝ)
    {H K Y : Hilbert} (P : Split lab.H H Y) (Q : Split x.H K Y)
    (hQ : ∀ X, Q.left.pull X = P.left.pull (lab.split.left.pull X))
    (u : lab.equipment.E) (hu : ‖u‖ = 1) :
    let V := stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s)))
    let U := stationPrefixIdleLift P (V.trans R.identify.symm)
    (∀ X, Commute (unitaryOp U) (Q.right.pull X)) ∧
    (∀ j (t : ℝ), pullOp U (Q.left.pull (unitaryOp (x.F.D (t • G 0 j)))) =
      Q.left.pull ((QG.Scalar.Laboratory.faceFlight w z l s).pull
        (unitaryOp (w.W (t • axis T (j.1.val,j.2)))))) ∧
    ∀ A, pullOp U (P.left.pull (pullOp R.identify A)) = P.left.pull (pullOp V A) := by
  intro V U
  let Z := V.trans R.identify.symm
  obtain ⟨hE,hW,hA⟩ := flight_lab_return R z l s
  have hZ := Records.left_of_commute lab.split u hu (unitaryOp Z) hE
  refine ⟨?_,?_,?_⟩
  · intro X
    rw [show unitaryOp U = _ from stationPrefixIdleLift_op P Z,← hZ,← hQ]
    exact Records.split_commute Q _ X
  · intro j t
    rw [hQ,hQ,flight_idle_pull]
    exact congrArg P.left.pull (hW j t)
  · intro A
    rw [flight_idle_pull]
    exact congrArg P.left.pull (hA A)

end QG.Scalar.Fields
