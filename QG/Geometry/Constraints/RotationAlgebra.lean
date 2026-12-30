import QG.Geometry.Constraints.SpatialSimilarity
import QG.Geometry.Constraints.FrameConstraints

/-! Algebra of the orthogonal action on matrices, vectors and connections. -/

noncomputable section

open Matrix

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

theorem mat_add (A B : Mat3) : T.mat (A + B) = T.mat A + T.mat B := by
  simp only [mat, Matrix.mul_add, Matrix.add_mul]

theorem mat_sub (A B : Mat3) : T.mat (A - B) = T.mat A - T.mat B := by
  simp only [mat, Matrix.mul_sub, Matrix.sub_mul]

theorem mat_smul (r : ℝ) (A : Mat3) : T.mat (r • A) = r • T.mat A := by
  simp only [mat, Matrix.mul_smul, Matrix.smul_mul]

theorem mat_mul (A B : Mat3) : T.mat (A * B) = T.mat A * T.mat B := by
  simp only [mat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T.Rᵀ T.R, T.ortho, Matrix.one_mul]

theorem mat_one : T.mat 1 = 1 := by
  rw [mat, Matrix.mul_one, T.ortho']

theorem mat_transpose (A : Mat3) : (T.mat A)ᵀ = T.mat Aᵀ := by
  simp only [mat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem mat_det (A : Mat3) : (T.mat A).det = A.det := by
  have hdet : T.R.det * T.Rᵀ.det = 1 := by
    rw [← Matrix.det_mul, T.ortho', Matrix.det_one]
  rw [mat, Matrix.det_mul, Matrix.det_mul]
  calc
    (T.R.det * A.det) * T.Rᵀ.det = A.det * (T.R.det * T.Rᵀ.det) := by ac_rfl
    _ = A.det := by rw [hdet, mul_one]

theorem mat_inv (A : Mat3) : (T.mat A)⁻¹ = T.mat A⁻¹ := by
  have hR : T.R⁻¹ = T.Rᵀ := Matrix.inv_eq_right_inv T.ortho'
  have hRt : (T.Rᵀ)⁻¹ = T.R := Matrix.inv_eq_right_inv T.ortho
  simp only [mat, Matrix.mul_inv_rev, hR, hRt, Matrix.mul_assoc]

theorem mat_trace (A : Mat3) : (T.mat A).trace = A.trace := by
  rw [mat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, T.ortho, Matrix.one_mul]

theorem mat_dot (A B : Mat3) : dot3 (T.mat A) (T.mat B) = dot3 A B := by
  rw [dot3_trace, dot3_trace, T.mat_transpose, ← T.mat_mul, T.mat_trace]

theorem vec_add (u v : Axis → ℝ) : T.vec (u + v) = T.vec u + T.vec v := by
  exact Matrix.mulVec_add T.R u v

theorem vec_smul (r : ℝ) (u : Axis → ℝ) : T.vec (r • u) = r • T.vec u := by
  exact Matrix.mulVec_smul T.R r u

theorem mat_vec (A : Mat3) (u : Axis → ℝ) : T.mat A *ᵥ T.vec u = T.vec (A *ᵥ u) := by
  simp only [vec, mat, Matrix.mulVec_mulVec, Matrix.mul_assoc, T.ortho, Matrix.mul_one]

theorem vec_dot (u v : Axis → ℝ) : dotProduct (T.vec u) (T.vec v) = dotProduct u v := by
  have h := Matrix.dotProduct_transpose_mulVec T.R u (T.vec v)
  rw [vec, Matrix.mulVec_mulVec, T.ortho, Matrix.one_mulVec] at h
  exact (dotProduct_comm _ _).trans h.symm

theorem conn_contract (Γ : Axis → Axis → Axis → ℝ) (A : Mat3) (i : Axis) :
    (∑ j, ∑ k, T.conn Γ i j k * T.mat A j k) =
      T.vec (fun a => ∑ b, ∑ d, Γ a b d * A b d) i := by
  calc
    _ = ∑ a, T.R i a * dot3 (T.mat (Matrix.of (Γ a))) (T.mat A) := by
      simp only [conn, dot3, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [T.mat_dot]
      rfl

end QG.Geometry.SpatialSimilarity
