import QG.Scalar.Fields.Flight.Columns.FlightFrameAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameSolveAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlipStar

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

open scoped Topology

open scoped Matrix

variable {ι κ ν : Type*}

theorem flight_frame_matrix_flip_mul [Fintype κ]
    (A : Matrix ι κ (Op)) (B : Matrix κ ν (Op)) :
    (A * B).map flightFrameFlip = A.map flightFrameFlip * B.map flightFrameFlip := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, flight_frame_flip_mul]


theorem flight_frame_matrix_flip_star (A : Matrix ι κ (Op)) :
    Aᴴ.map flightFrameFlip = (A.map flightFrameFlip)ᴴ := by
  apply Matrix.ext
  intro i j
  exact flight_frame_flip_star (A j i)


theorem flight_frame_solve_real [Fintype ι] [DecidableEq ι] (H N : Matrix ι ι (Op))
    (hH : H.map flightFrameFlip = H) (hN : N.map flightFrameFlip = N) (m : ℕ) :
    (flightFrameApproxInverse H N m).map flightFrameFlip = flightFrameApproxInverse H N m := by
  let F : Op →+* Op :=
    { toFun := flightFrameFlip
      map_zero' := map_zero flightFrameFlip
      map_add' := map_add flightFrameFlip
      map_mul' := flight_frame_flip_mul
      map_one' := by
        apply ContinuousLinearMap.ext
        intro u
        change flightFrameJ (flightFrameJ u) = u
        exact flight_frame_J.1.2.2.1 u }
  let G : Matrix ι ι Op →+* Matrix ι ι Op := F.mapMatrix
  change G (flightFrameApproxInverse H N m) = flightFrameApproxInverse H N m
  change G H = H at hH
  change G N = N at hN
  simp only [flightFrameApproxInverse, map_mul, map_sum, map_pow, map_sub, map_one, hH, hN]


theorem flight_frame_act_flip [Fintype κ]
    (A : Matrix ι κ (Op)) (v : κ → FourierLp) (i : ι) :
    flightFrameJ (flightFrameAct A v i) =
      flightFrameAct (A.map flightFrameFlip) (fun j => flightFrameJ (v j)) i := by
  simp only [flightFrameAct, map_sum, Matrix.map_apply, flight_frame_flip_apply, flight_frame_J.1.2.2.1]

end QG.Scalar.Fields
