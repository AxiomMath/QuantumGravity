import QG.Scalar.Fields.Flight.Instruments.FlightPhysicalMatrix
import QG.Scalar.Measurements.Stations.Pulses.StationPulseRow

/-! The waited writer and reader cuts, with the equipment
rotation and the square on the actual common carrier. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null Witness Recognition
open Canonical.StationFlags QG.Scalar.Measurements.Stations
open private stationPull_apply stationLeft_mul
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x}
  {lab : Apparatus x} {ι : Type} {T : OscFrame w ι} {I : Finset ι}
  {G : ℝ → AxisIndex ↥I → Amp} {H Y : Hilbert}

private theorem flight_pull_mul (U : Unitary H H) (A B : Op H) :
    pullOp U (A * B) = pullOp U A * pullOp U B := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [stationPull_apply,mul_apply_eq_comp,LinearIsometryEquiv.apply_symm_apply]

private theorem flight_pull_wait (U : Unitary lab.H lab.H)
    (hu : ∀ X, pullOp U (lab.split.right.pull X) = lab.split.right.pull X)
    (A : Op lab.H) (l a s : ℝ) :
    pullOp U (pullOp (stationCopyBattery lab l a s) A) =
      pullOp (stationCopyBattery lab l a s) (pullOp U A) := by
  let E := stationCopyBattery lab l a s
  have hE : unitaryOp E = lab.split.right.pull
      (unitaryOp (Oscillator.waitUnitary c.hbar lab.A (l*(s-a)))) :=
    stationCopyBattery_op lab l a s
  have hi : unitaryOp E.symm = lab.split.right.pull
      (unitaryOp (Oscillator.waitUnitary c.hbar lab.A (l*(s-a))).symm) := by
    rw [← show (unitaryOp E).adjoint = unitaryOp E.symm from E.adjoint_eq_symm,
      hE,← pullAdjoint lab.split.right.toOperation]
    exact congrArg lab.split.right.pull (Oscillator.waitUnitary c.hbar lab.A (l*(s-a))).adjoint_eq_symm
  change pullOp U (unitaryOp E.symm * A * unitaryOp E) =
    unitaryOp E.symm * pullOp U A * unitaryOp E
  rw [flight_pull_mul,flight_pull_mul,hE,hi,hu,hu]

/-- Feed the laboratory matrix or its square to
`flight_physical_matrix`. The equalities identify the unaltered
waited cuts on both sides, including the preceding battery phase. -/
theorem flight_waited_matrix (P : Split lab.H H Y) (R : Return lab T I G)
    (A : Op lab.H) (ha : StationMatrixOn lab.split (G 0) (pullOp R.identify A))
    (hn : ‖A‖ ≤ 1) (z : Label) (l a s : ℝ) :
    let C := pullOp (stationCopyBattery lab l a s) A
    let U := stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s)))
    let X := stationWaitedCut P R A l a s
    let Y₀ := P.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp U A))
    (StationMatrixOn lab.split (G 0) (pullOp R.identify C) ∧ ‖C‖ ≤ 1 ∧
      P.left.pull (pullOp R.identify C) = X ∧ P.left.pull (pullOp U C) = Y₀) ∧
    (StationMatrixOn lab.split (G 0) (pullOp R.identify (C^2)) ∧ ‖C^2‖ ≤ 1 ∧
      P.left.pull (pullOp R.identify (C^2)) = X^2 ∧ P.left.pull (pullOp U (C^2)) = Y₀^2) := by
  intro C U X Y₀
  have hE (B : Op lab.equipment) : pullOp U (lab.split.right.pull B) = lab.split.right.pull B := by
    have hc : Commute (unitaryOp U) (lab.split.right.pull B) := by
      rw [show unitaryOp U = _ from stationPrefixIdleLift_op lab.split
        ((entrance w z l).trans (x.wait (l*s)))]
      exact Records.split_commute lab.split _ _
    apply ContinuousLinearMap.ext
    intro v
    exact U.symm_apply_eq.mpr (DFunLike.congr_fun hc.eq v).symm
  have hX : P.left.pull (pullOp R.identify C) = X :=
    congrArg P.left.pull (flight_pull_wait R.identify R.equipment A l a s)
  have hY : P.left.pull (pullOp U C) = Y₀ :=
    congrArg P.left.pull (flight_pull_wait U hE A l a s)
  have hC : StationMatrixOn lab.split (G 0) (pullOp R.identify C) := by
    dsimp only [C]
    rw [flight_pull_wait R.identify R.equipment]
    intro B hb h
    let E := stationCopyBattery lab l a s
    have he : Commute B (unitaryOp E) := by
      rw [show unitaryOp E = _ from stationCopyBattery_op lab l a s]
      exact hb _
    have hi : Commute B (unitaryOp E.symm) := by
      rw [← show (unitaryOp E).adjoint = unitaryOp E.symm from E.adjoint_eq_symm,
        show unitaryOp E = _ from stationCopyBattery_op lab l a s,
        ← pullAdjoint lab.split.right.toOperation]
      exact hb _
    exact (hi.mul_right (ha B hb h)).mul_right he
  have hBound : ‖C‖ ≤ 1 := (stationPullNorm _ _).trans hn
  refine ⟨⟨hC,hBound,hX,hY⟩,?_,?_,?_,?_⟩
  · rw [pow_two,flight_pull_mul]
    exact fun B he hw => (hC B he hw).mul_right (hC B he hw)
  · rw [pow_two]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hBound).trans hBound)
  · rw [pow_two,flight_pull_mul,← stationLeft_mul,hX,pow_two]
  · rw [pow_two,flight_pull_mul,← stationLeft_mul,hY,pow_two]

end QG.Scalar.Fields
