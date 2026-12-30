import QG.ScalarModel.NullProfiles
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Matrix identities for the tangential trace-free projection and its rotation. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null Matrix
open scoped Matrix

namespace QG.Scalar.Barriers

theorem dot3_eq_trace (A B : Mat3) : dot3 A B = (Aᵀ * B).trace := by
  simp only [dot3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem dot3_comm (A B : Mat3) : dot3 A B = dot3 B A := by
  simp only [dot3, mul_comm]

theorem dot3_scale (a b : ℝ) (A B : Mat3) : dot3 (a • A) (b • B) = a * b * dot3 A B := by
  simp only [dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem normal_dot_normal (n : Space3) (hn : ‖n‖ = 1) :
    (fun i => n i) ⬝ᵥ (fun i => n i) = 1 := by
  simp only [dotProduct, ← pow_two, ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]

private theorem project_as_rank_one (n : Space3) (hn : ‖n‖ = 1) :
    Project n = 1 - vecMulVec (fun i => n i) (fun i => n i) := by
  ext i j
  simp [Project, hn, kr, Matrix.one_apply, vecMulVec_apply]

private theorem project_transpose (n : Space3) (hn : ‖n‖ = 1) :
    (Project n)ᵀ = Project n := by
  rw [project_as_rank_one n hn, Matrix.transpose_sub, Matrix.transpose_one,
    transpose_vecMulVec]

private theorem project_mul_self (n : Space3) (hn : ‖n‖ = 1) :
    Project n * Project n = Project n := by
  rw [project_as_rank_one n hn]
  simp [sub_mul, mul_sub, vecMulVec_mul_vecMulVec, normal_dot_normal n hn]

private theorem project_trace (n : Space3) (hn : ‖n‖ = 1) : (Project n).trace = 2 := by
  rw [project_as_rank_one n hn, trace_sub, trace_one, trace_vecMulVec, normal_dot_normal n hn]
  norm_num

private theorem trace_project_product (n : Space3) (hn : ‖n‖ = 1) (A : Mat3) :
    (Project n * A * Project n).trace = (Project n * A).trace := by
  rw [trace_mul_cycle, project_mul_self n hn]

theorem ttproject_transpose (n : Space3) (hn : ‖n‖ = 1) (A : Mat3) (hA : Aᵀ = A) :
    (TTproject n A)ᵀ = TTproject n A := by
  simp [TTproject, Matrix.transpose_mul, project_transpose n hn, hA, Matrix.mul_assoc]

theorem ttproject_trace (n : Space3) (hn : ‖n‖ = 1) (A : Mat3) :
    (TTproject n A).trace = 0 := by
  simp only [TTproject, trace_sub, trace_project_product n hn, trace_smul, smul_eq_mul,
    project_trace n hn]
  ring

theorem project_mul_ttproject (n : Space3) (hn : ‖n‖ = 1) (A : Mat3) :
    Project n * TTproject n A = TTproject n A := by
  simp only [TTproject, mul_sub, Matrix.mul_smul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, project_mul_self n hn]

theorem ttproject_mul_project (n : Space3) (hn : ‖n‖ = 1) (A : Mat3) :
    TTproject n A * Project n = TTproject n A := by
  simp only [TTproject, sub_mul, smul_mul]
  rw [Matrix.mul_assoc (Project n * A), project_mul_self n hn]

theorem ttproject_mul_normal (n : Space3) (hn : ‖n‖ = 1) (A : Mat3) :
    TTproject n A *ᵥ (fun i => n i) = 0 := by
  have h0 : Project n *ᵥ (fun i => n i) = 0 := by
    rw [project_as_rank_one n hn, Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec,
      normal_dot_normal n hn]
    simp
  rw [← ttproject_mul_project n hn A, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem dot3_ttproject (n : Space3) (hn : ‖n‖ = 1) (A B : Mat3)
    (hA : Aᵀ = A) (hB : Bᵀ = B) (hAtr : A.trace = 0) (hBtr : B.trace = 0) :
    dot3 (TTproject n A) (TTproject n B) =
      dot3 A B - 2 * ((A *ᵥ fun i => n i) ⬝ᵥ (B *ᵥ fun i => n i)) +
        ((fun i => n i) ⬝ᵥ A *ᵥ (fun i => n i)) *
        ((fun i => n i) ⬝ᵥ B *ᵥ (fun i => n i)) / 2 := by
  let P := Project n
  let v : Axis → ℝ := fun i => n i
  let U := vecMulVec v v
  have hP : P = 1 - U := project_as_rank_one n hn
  have hPP : P * P = P := project_mul_self n hn
  have hPtr : P.trace = 2 := project_trace n hn
  have hsplit : (TTproject n A * TTproject n B).trace =
      (P * A * P * B).trace - (P * A).trace * (P * B).trace / 2 := by
    have hPA : (P * A * P * P).trace = (P * A).trace := by
      rw [Matrix.mul_assoc (P * A), hPP]
      exact trace_project_product n hn A
    have hPB : (P * (P * B * P)).trace = (P * B).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
      exact trace_project_product n hn B
    have hPAB : (P * A * P * (P * B * P)).trace = (P * A * P * B).trace := by
      calc
        _ = (P * A * P * (P * B) * P).trace := by rw [Matrix.mul_assoc (P * A * P)]
        _ = (P * (P * A * P * (P * B))).trace := trace_mul_comm _ _
        _ = (P * P * A * (P * P) * B).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP]
    change (((P * A * P) - ((P * A).trace / 2) • P) *
      ((P * B * P) - ((P * B).trace / 2) • P)).trace = _
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul]
    rw [hPAB, hPA, hPB, hPP, hPtr]
    ring
  have hUtr (M : Mat3) : (U * M).trace = v ⬝ᵥ M *ᵥ v := by
    simp [U, vecMulVec_mul, dotProduct_mulVec, dotProduct_comm]
  have hvA : v ᵥ* A = A *ᵥ v := by rw [← Matrix.mulVec_transpose, hA]
  have hvB : v ᵥ* B = B *ᵥ v := by rw [← Matrix.mulVec_transpose, hB]
  have hUA : (P * A).trace = -(v ⬝ᵥ A *ᵥ v) := by
    rw [hP, sub_mul, one_mul, trace_sub, hAtr, hUtr, zero_sub]
  have hUB : (P * B).trace = -(v ⬝ᵥ B *ᵥ v) := by
    rw [hP, sub_mul, one_mul, trace_sub, hBtr, hUtr, zero_sub]
  have hUAB : (U * A * B).trace = (A *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [Matrix.mul_assoc, hUtr, ← Matrix.mulVec_mulVec, dotProduct_mulVec v A, hvA]
  have hAUB : (A * U * B).trace = (A *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [trace_mul_cycle, trace_mul_cycle B A U, Matrix.mul_assoc, hUtr,
      ← Matrix.mulVec_mulVec, dotProduct_mulVec v B, hvB, dotProduct_comm]
  have hUAUB : (U * A * U * B).trace = (v ⬝ᵥ A *ᵥ v) * (v ⬝ᵥ B *ᵥ v) := by
    have hUAU : U * A * U = (v ⬝ᵥ A *ᵥ v) • U := by
      change (vecMulVec v v * A * vecMulVec v v) = _
      rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, ← dotProduct_mulVec]
    rw [hUAU, Matrix.smul_mul, trace_smul, hUtr]
    rfl
  rw [dot3_eq_trace, ttproject_transpose n hn A hA, hsplit, hUA, hUB, hP]
  rw [dot3_eq_trace, hA]
  simp only [sub_mul, mul_sub, one_mul, mul_one, trace_sub, hUAB, hAUB, hUAUB]
  ring

theorem crossMatrix_transpose (n : Space3) : (crossMatrix n)ᵀ = -crossMatrix n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

private theorem crossMatrix_mul_normal (n : Space3) :
    crossMatrix n *ᵥ (fun i => n i) = 0 := by
  funext i
  fin_cases i <;> simp [crossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem crossMatrix_zero : crossMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

theorem crossMatrix_transpose_mul (n : Space3) (hn : ‖n‖ = 1) :
    (crossMatrix n)ᵀ * crossMatrix n = Project n := by
  have he : (∑ i, n i ^ 2) = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  rw [Fin.sum_univ_three] at he
  rw [project_as_rank_one n hn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMatrix, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply] <;>
    first | (solve | ring) | linear_combination he

private theorem crossMatrix_mul_project (n : Space3) (hn : ‖n‖ = 1) :
    crossMatrix n * Project n = crossMatrix n := by
  rw [project_as_rank_one n hn, mul_sub, mul_one, mul_vecMulVec, crossMatrix_mul_normal]
  ext i j
  simp [vecMulVec]

private theorem project_mul_crossMatrix (n : Space3) (hn : ‖n‖ = 1) :
    Project n * crossMatrix n = crossMatrix n := by
  have h := congrArg Matrix.transpose (crossMatrix_mul_project n hn)
  simpa [Matrix.transpose_mul, project_transpose n hn, crossMatrix_transpose] using h

private theorem trace_mul_crossMatrix_eq_zero (n : Space3) (A : Mat3) (hA : Aᵀ = A) :
    (A * crossMatrix n).trace = 0 := by
  have ht := Matrix.trace_transpose (A * crossMatrix n)
  rw [transpose_mul, crossMatrix_transpose, hA, neg_mul, trace_neg, trace_mul_comm] at ht
  linarith

private theorem crossMatrix_anticommutator (n : Space3) (A : Mat3) (hA : Aᵀ = A) :
    crossMatrix n * A + A * crossMatrix n =
      A.trace • crossMatrix n - crossMatrix (WithLp.toLp 2 (A *ᵥ fun i => n i)) := by
  have h10 : A 1 0 = A 0 1 := congrArg (fun M : Mat3 => M 0 1) hA
  have h20 : A 2 0 = A 0 2 := congrArg (fun M : Mat3 => M 0 2) hA
  have h21 : A 2 1 = A 1 2 := congrArg (fun M : Mat3 => M 1 2) hA
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      crossMatrix, h10, h20, h21] <;> ring

theorem crossMatrix_ttproject_symm (n : Space3) (hn : ‖n‖ = 1) (A : Mat3) (hA : Aᵀ = A) :
    (crossMatrix n * TTproject n A)ᵀ = crossMatrix n * TTproject n A := by
  let T := TTproject n A
  have ht := crossMatrix_anticommutator n T (ttproject_transpose n hn A hA)
  rw [ttproject_trace n hn A, ttproject_mul_normal n hn A] at ht
  have ht' : crossMatrix n * T + T * crossMatrix n = 0 := by
    simpa [crossMatrix_zero] using ht
  rw [transpose_mul, ttproject_transpose n hn A hA, crossMatrix_transpose, mul_neg]
  change -(T * crossMatrix n) = _
  exact (eq_neg_of_add_eq_zero_left ht').symm

theorem dot3_crossMatrix_ttproject (n : Space3) (hn : ‖n‖ = 1) (A B : Mat3) :
    dot3 (crossMatrix n * TTproject n A) (crossMatrix n * TTproject n B) =
      dot3 (TTproject n A) (TTproject n B) := by
  rw [dot3_eq_trace, dot3_eq_trace, transpose_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (crossMatrix n)ᵀ,
    crossMatrix_transpose_mul n hn, project_mul_ttproject n hn B]

theorem trace_cartesian_ttproject_cross (n : Space3) (hn : ‖n‖ = 1) (A B : Mat3)
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    dot3 (TTproject n A) (crossMatrix n * TTproject n B) =
      (A * crossMatrix n * B).trace -
      ((A *ᵥ fun i => n i) ⬝ᵥ (crossMatrix n *ᵥ (B *ᵥ fun i => n i))) := by
  let P := Project n
  let C := crossMatrix n
  let S := C * TTproject n B
  let v : Axis → ℝ := fun i => n i
  have hPS : P * S = S := by
    rw [show S = C * TTproject n B by rfl, ← Matrix.mul_assoc, project_mul_crossMatrix n hn]
  have hSP : S * P = S := by
    rw [show S = C * TTproject n B by rfl, Matrix.mul_assoc, ttproject_mul_project n hn]
  have hStr : S.trace = 0 := by
    change (C * TTproject n B).trace = _
    rw [trace_mul_comm]
    exact trace_mul_crossMatrix_eq_zero n _ (ttproject_transpose n hn B hB)
  have hS : (TTproject n A * S).trace = (A * S).trace := by
    have hp : (P * A * P * S).trace = (A * S).trace := by
      calc
        _ = (P * (A * S)).trace := by
          rw [Matrix.mul_assoc (P * A) P S, hPS, Matrix.mul_assoc]
        _ = (A * S * P).trace := trace_mul_comm _ _
        _ = _ := by rw [Matrix.mul_assoc, hSP]
    change (((P * A * P) - ((P * A).trace / 2) • P) * S).trace = _
    simp only [sub_mul, smul_mul, trace_sub, trace_smul, hp, hPS, hStr, smul_zero, sub_zero]
  have hCS : (A * S).trace = (A * C * B * P).trace := by
    have hCP : C * P = C := crossMatrix_mul_project n hn
    change (A * (C * (P * B * P - ((P * B).trace / 2) • P))).trace = _
    simp only [mul_sub, Matrix.mul_smul, trace_sub, trace_smul]
    rw [← Matrix.mul_assoc C, ← Matrix.mul_assoc C, hCP,
      ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, trace_mul_crossMatrix_eq_zero n A hA,
      smul_zero, sub_zero]
  have hRank :
      (A * C * B * vecMulVec v v).trace = (A *ᵥ v) ⬝ᵥ (C *ᵥ (B *ᵥ v)) := by
    rw [mul_vecMulVec, trace_vecMulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm _ v, dotProduct_mulVec v A, ← Matrix.mulVec_transpose, hA]
  rw [dot3_eq_trace, ttproject_transpose n hn A hA]
  change (TTproject n A * S).trace = _
  have hP : P = 1 - vecMulVec v v := project_as_rank_one n hn
  rw [hS, hCS, hP, mul_sub, mul_one, trace_sub, hRank]

end QG.Scalar.Barriers
