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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι (Op)

def flightFrameApproxInverse (H N : Mat) (m : ℕ) : Mat :=
  N * ∑ j ∈ Finset.range m, (1 - H*N)^j

theorem flight_frame_solve_algebra (H N : Mat) (m : ℕ) :
    1 - H * flightFrameApproxInverse H N m = (1 - H*N)^m ∧
    (star H = H → star N = N → star (flightFrameApproxInverse H N m) = flightFrameApproxInverse H N m) ∧
    ∀ C : Mat, C * N = N → C * flightFrameApproxInverse H N m = flightFrameApproxInverse H N m := by
  unfold flightFrameApproxInverse
  refine ⟨?_, ?_, ?_⟩
  · have hGeom : H * N * (∑ j ∈ Finset.range m, (1 - H*N)^j) = 1 - (1 - H*N)^m := by
      simpa only [sub_sub_cancel] using mul_neg_geom_sum (1 - H*N) m
    rw [← mul_assoc, hGeom, sub_sub_cancel]
  · intro hH hN
    have hMul : SemiconjBy N (H*N) (N*H) := (mul_assoc N H N).symm
    have hStep : SemiconjBy N (1 - H*N) (1 - N*H) := (SemiconjBy.one_right N).sub_right hMul
    have hStar : star (1 - H*N) = 1 - N*H := by
      change (1 - H*N).conjTranspose = 1 - N*H
      change H.conjTranspose = H at hH
      change N.conjTranspose = N at hN
      calc
        _ = (1 : Mat).conjTranspose - (H*N).conjTranspose := Matrix.conjTranspose_sub (1 : Mat) (H*N)
        _ = _ := by
          rw [show (1 : Mat).conjTranspose = 1 from Matrix.conjTranspose_one,
            Matrix.conjTranspose_mul H N, hN, hH]
    simp only [star_mul, star_sum, star_pow, hN, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hStar]
      exact (hStep.pow_right j).eq.symm
  · intro C hC
    rw [← mul_assoc, hC]

end QG.Scalar.Fields
