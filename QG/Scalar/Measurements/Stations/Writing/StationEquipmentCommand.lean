import QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
import QG.Scalar.Measurements.Stations.Writing.StationOrdinaryCommand

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Records (left_of_commute swapLegs)
open private stationPull_commute from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

variable {c : Constants} {x : Realized c}

private theorem stationOrdinaryCommand_commute_equipment (lab : Apparatus x) (L a t : ℝ)
    (h : ℝ → ℝ) (A : Op lab.H) (U : ℝ → Unitary lab.H lab.H) (p : Prop) (s : ℝ)
    (E : Op lab.equipment)
    (hU : ∀ D, pullOp (U s) (lab.split.right.pull D) = lab.split.right.pull D)
    (hA : Commute (pullOp (stationCopyBattery lab L a s) A) (lab.split.right.pull E)) :
    Commute (stationOrdinaryCommand lab L a t h A U p s) (lab.split.right.pull E) := by
  unfold stationOrdinaryCommand
  split
  · let W := stationCopyBattery lab L a s
    have hWait : pullOp (U s) (unitaryOp W) = unitaryOp W := by
      change pullOp (U s) (unitaryOp (stationCopyBattery lab L a s)) =
        unitaryOp (stationCopyBattery lab L a s)
      rw [stationCopyBattery_op, hU]
    have hSwap : W.trans (U s) = (U s).trans W := by
      ext v
      change U s (W v) = W (U s v)
      have hFixed := DFunLike.congr_fun hWait v
      change (U s).symm (W (U s v)) = W v at hFixed
      exact ((U s).symm_apply_eq.mp hFixed).symm
    have hPull (C D : Unitary lab.H lab.H) :
        pullOp (C.trans D) A = pullOp C (pullOp D A) :=
      ContinuousLinearMap.ext fun _ => rfl
    change Commute ((-Complex.I * (h (s-t):ℂ)) •
      ((1 : Op lab.H) + pullOp W (pullOp (U s) A))) (lab.split.right.pull E)
    rw [← hPull, hSwap, hPull]
    have hLift := stationPull_commute (U s) hA
    rw [hU] at hLift
    exact ((Commute.one_left _).add_left hLift).smul_left _
  · exact Commute.zero_left _

/-- Returns, pulse factors and masks preserve separation of the equipment tests. -/
theorem StationEquipmentApart.command (lab : Apparatus x) (L a t b u : ℝ)
    (h g : ℝ → ℝ) (A B : Op lab.H) (U V : ℝ → Unitary lab.H lab.H)
    (p q : Prop) (s r : ℝ)
    (hU : ∀ E, pullOp (U s) (lab.split.right.pull E) = lab.split.right.pull E)
    (hV : ∀ E, pullOp (V r) (lab.split.right.pull E) = lab.split.right.pull E)
    (hAB : StationEquipmentApart lab.split (pullOp (stationCopyBattery lab L a s) A)
      (pullOp (stationCopyBattery lab L b r) B)) :
    StationEquipmentApart lab.split
      (stationOrdinaryCommand lab L a t h A U p s)
      (stationOrdinaryCommand lab L b u g B V q r) := by
  intro T hField hTest
  let E := sandwich (pairWith (swapLegs lab.split) x.o) T
  have hEq : lab.split.right.pull E = T :=
    left_of_commute (swapLegs lab.split) x.o (Cutoffs.vacuumNorm x.D) T hField
  rw [← hEq]
  apply stationOrdinaryCommand_commute_equipment lab L a t h A U p s E hU
  rw [hEq]
  apply hAB T hField
  intro F hF
  exact hTest F (stationOrdinaryCommand_commute_equipment lab L b u g B V q r F hV hF)

end QG.Scalar.Measurements.Stations
