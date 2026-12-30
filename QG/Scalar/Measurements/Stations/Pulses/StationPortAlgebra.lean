import QG.Canonical.StationFlags
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The sign of the exchanged port coefficient in the physical
quadratic. Its trace needs only the exact symplectic Gram at zero. -/

noncomputable section

open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations
open QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {α β : Type} [Fintype α] [Fintype β]

theorem station_symplectic_transpose (α : Type) :
    (symplecticMatrix α).transpose = -symplecticMatrix α := by
  ext ⟨i,s⟩ ⟨j,t⟩
  cases s <;> cases t <;> by_cases h : i = j <;> simp [symplecticMatrix,h,Ne.symm]

theorem station_symplectic_sq (α : Type) [Fintype α] :
    symplecticMatrix α * symplecticMatrix α = -1 := by
  ext ⟨i,s⟩ ⟨j,t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases s <;> cases t <;>
    simp [symplecticMatrix,Matrix.one_apply,mul_ite]
  split <;> simp_all

theorem station_adjoint_mul_J (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    symplecticAdjoint A * (-symplecticMatrix α) = -symplecticMatrix β * A.transpose := by
  rw [symplecticAdjoint, Matrix.mul_assoc, Matrix.mul_neg, station_symplectic_sq,
    neg_neg, Matrix.mul_one]

theorem station_J_mul_adjoint_transpose (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    -symplecticMatrix α * (symplecticAdjoint A).transpose = A * -symplecticMatrix β := by
  simp only [symplecticAdjoint,Matrix.transpose_mul,Matrix.transpose_neg,
    station_symplectic_transpose,Matrix.transpose_transpose,neg_neg]
  rw [← Matrix.mul_assoc, neg_mul_neg, station_symplectic_sq, Matrix.neg_mul,
    Matrix.one_mul, Matrix.mul_neg]

def stationQuadraticMatrix (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ) :=
  let X := symplecticAdjoint A
  let K := D * X - A * symplecticAdjoint D - A * (X * D) * X
  (1/4:ℝ) • (K * (-symplecticMatrix α))

/-- The two occurrences of the projected velocity cancel on the ports.
Cyclically moving the last complex structure gives the minus sign. -/
theorem station_port_trace (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : symplecticAdjoint A * A = 1) :
    (symplecticAdjoint A * stationQuadraticMatrix A D *
      (symplecticAdjoint A).transpose).trace =
      -(1/4:ℝ) * (A.transpose * symplecticMatrix α * D).trace := by
  let X := symplecticAdjoint A
  let K := D * X - A * symplecticAdjoint D - A * (X * D) * X
  have hXA : X * A = 1 := hA
  have hK : X * K * A = -(symplecticAdjoint D * A) := by
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hXA, Matrix.mul_one]
    rw [← Matrix.mul_assoc X A, hXA, Matrix.one_mul,
      ← Matrix.mul_assoc X A, hXA, Matrix.one_mul]
    abel
  have htr : (D.transpose * symplecticMatrix α * A).trace =
      -(A.transpose * symplecticMatrix α * D).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose,station_symplectic_transpose,Matrix.neg_mul,
      Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
  change (X * ((1/4:ℝ) • (K * (-symplecticMatrix α))) * X.transpose).trace = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.mul_assoc,Matrix.mul_assoc,station_J_mul_adjoint_transpose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hK,neg_mul_neg,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, symplecticAdjoint,
    ← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_neg,station_symplectic_sq,
    neg_neg,Matrix.one_mul,htr,smul_eq_mul,mul_neg,neg_mul]

end QG.Scalar.Measurements.Stations
