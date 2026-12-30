import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle

/-! Transport of the returned station axes through the actual laboratory flight. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.StationFlags QG.Witness QG.Recognition
open QG.Scalar.Measurements.Stations (stationPrefixIdleLift stationPrefixIdleLift_op)

set_option autoImplicit false

/-- The laboratory return fixes the equipment and pulls the returned axes through the
actual entrance and wait. -/
theorem flight_lab_return {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {lab : Apparatus x} {T : OscFrame w ι} {I : Finset ι}
    {G : ℝ → AxisIndex ↥I → Amp} (R : Return lab T I G) (z : Label) (l s : ℝ) :
    let V := stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s)))
    let U := V.trans R.identify.symm
    (∀ X, Commute (unitaryOp U) (lab.split.right.pull X)) ∧
    (∀ j (t : ℝ), pullOp U (lab.split.left.pull (unitaryOp (x.F.D (t • G 0 j)))) =
      lab.split.left.pull ((QG.Scalar.Laboratory.faceFlight w z l s).pull
        (unitaryOp (w.W (t • axis T (j.1.val,j.2)))))) ∧
    ∀ A, pullOp U (pullOp R.identify A) = pullOp V A := by
  intro V U
  let P := (entrance w z l).trans (x.wait (l*s))
  have hV : unitaryOp V = lab.split.left.pull (unitaryOp P) :=
    stationPrefixIdleLift_op lab.split P
  have hVInv : unitaryOp V.symm = lab.split.left.pull (unitaryOp P.symm) := by
    have hAdjV : (unitaryOp V).adjoint = unitaryOp V.symm := V.adjoint_eq_symm
    have hAdjP : (unitaryOp P).adjoint = unitaryOp P.symm := P.adjoint_eq_symm
    rw [← hAdjV, hV, ← pullAdjoint lab.split.left.toOperation, hAdjP]
  have hCancel (A : Op lab.H) : pullOp U (pullOp R.identify A) = pullOp V A := by
    calc
      _ = pullOp V (pullOp R.identify.symm (pullOp R.identify A)) :=
        ContinuousLinearMap.ext fun _ => rfl
      _ = _ := by
        rw [show pullOp R.identify.symm (pullOp R.identify A) = A from
          by simpa only [LinearIsometryEquiv.symm_symm] using cancelPull R.identify.symm A]
  have hFlight (B : Op x.H) :
      pullOp V (lab.split.left.pull B) = lab.split.left.pull ((QG.Scalar.Laboratory.faceFlight w z l s).pull B) := by
    rw [QG.Scalar.Laboratory.faceFlight, rotationPull]
    change _ = lab.split.left.pull (pullOp P B)
    apply onTotal (pairTotal lab.split)
    rintro ⟨u, v⟩
    simp only [pullOp, hV, hVInv, mul_apply_eq_comp, lab.split.first]
  refine ⟨?_, ?_, hCancel⟩
  · intro X
    let B := lab.split.right.pull X
    have hComm : Commute (unitaryOp V) B := by
      rw [hV]
      exact Records.split_commute lab.split (unitaryOp P) X
    have hFixedV : pullOp V B = B := by
      apply ContinuousLinearMap.ext
      intro v
      change V.symm (B (V v)) = B v
      have hAt : V (B v) = B (V v) := DFunLike.congr_fun hComm.eq v
      rw [← hAt, V.symm_apply_apply]
    have hFixedU : pullOp U B = B := calc
      _ = pullOp U (pullOp R.identify B) := congrArg (pullOp U) (R.equipment X).symm
      _ = pullOp V B := hCancel B
      _ = _ := hFixedV
    show unitaryOp U * B = B * unitaryOp U
    apply ContinuousLinearMap.ext
    intro v
    change U (B v) = B (U v)
    have hAt : U.symm (B (U v)) = B v := DFunLike.congr_fun hFixedU v
    exact (U.symm_apply_eq.mp hAt).symm
  · intro j t
    rw [← R.axes j t, hCancel, hFlight]

end QG.Scalar.Fields
