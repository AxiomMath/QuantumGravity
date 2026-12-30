import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlocks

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
open QG.Scalar.Geometry.Dirichlet

variable {ι κ ν : Type*}

def flightFrameAct [Fintype κ] (M : Matrix ι κ (Op)) (u : κ → FourierLp) (i : ι) : FourierLp :=
  ∑ j, M i j (u j)

variable [Fintype κ]

theorem flight_frame_act_one [DecidableEq κ] (u : κ → FourierLp) :
    flightFrameAct (1 : Matrix κ κ (Op)) u = u := by
  funext i
  rw [flightFrameAct, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hji
    simp [hji.symm]


theorem flight_frame_act_mul [Fintype ν] (A : Matrix ι κ (Op)) (B : Matrix κ ν (Op)) (u : ν → FourierLp) :
    flightFrameAct (A * B) u = flightFrameAct A (flightFrameAct B u) := by
  funext i
  have hComp (P Q : Op) (v : FourierLp) : (P * Q) v = P (Q v) := rfl
  simp only [flightFrameAct, Matrix.mul_apply, sum_apply, map_sum, hComp]
  exact Finset.sum_comm


theorem flight_frame_act_add (A B : Matrix ι κ (Op)) (u : κ → FourierLp) :
    flightFrameAct (A+B) u = flightFrameAct A u + flightFrameAct B u := by
  funext i
  simp only [flightFrameAct, Matrix.add_apply, add_apply, Finset.sum_add_distrib, Pi.add_apply]


theorem flight_frame_act_sub (A B : Matrix ι κ (Op)) (u : κ → FourierLp) :
    flightFrameAct (A-B) u = flightFrameAct A u - flightFrameAct B u := by
  funext i
  simp only [flightFrameAct, Matrix.sub_apply, sub_apply, Finset.sum_sub_distrib, Pi.sub_apply]


theorem flight_frame_act_smul (z : ℂ) (A : Matrix ι κ (Op)) (u : κ → FourierLp) :
    flightFrameAct (z • A) u = z • flightFrameAct A u := by
  funext i
  simp only [flightFrameAct, Matrix.smul_apply, smul_apply, Pi.smul_apply, Finset.smul_sum]


theorem flight_frame_act_linear (A : Matrix ι κ (Op)) (u v : κ → FourierLp) (z : ℂ) :
    flightFrameAct A (u + v) = flightFrameAct A u + flightFrameAct A v ∧
    flightFrameAct A (z • u) = z • flightFrameAct A u := by
  constructor <;> funext i
  · simp only [flightFrameAct, Pi.add_apply, map_add, Finset.sum_add_distrib]
  · simp only [flightFrameAct, Pi.smul_apply, map_smul, Finset.smul_sum]

end QG.Scalar.Fields
