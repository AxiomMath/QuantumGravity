import QG.Scalar.Geometry.Normalization.PriorGaussianWickMean
import Mathlib.Analysis.Matrix.Order

/-! Second moments of the white Wick polynomials under finite covariance changes. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Geometry.PriorGaussian

open Boson

variable {k : ℕ}

private theorem wickPoly_matrix (B : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ)
    (r : ℝ) (z : Fin k → ℝ) :
    wickPoly B u r z = z ⬝ᵥ B *ᵥ z + u ⬝ᵥ z + r - B.trace := by
  classical
  unfold wickPoly wickLinear wickQuad Matrix.trace Matrix.diag
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct, mulVec, Finset.mul_sum]
  have h (i : Fin k) :
      (∑ j, B i j * (z i * z j)) = ∑ j, z i * (B i j * z j) :=
    Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  ring

private theorem gaussian_map_sqrt (Q : Matrix (Fin k) (Fin k) ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) Q).map
        (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ)) =
      (gaussLaw (0 : Fin k → ℝ)).map ((CFC.sqrt Q).mulVec) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (((PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable).comp (by fun_prop)) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, zero_add]
  rfl

private theorem wickPoly_mulVec (A B : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → ℝ) (r : ℝ) (z : Fin k → ℝ) :
    wickPoly B u r (A *ᵥ z) =
      wickPoly (Aᵀ * B * A) (Aᵀ *ᵥ u) (r + (Aᵀ * B * A).trace - B.trace) z := by
  rw [wickPoly_matrix, wickPoly_matrix]
  have hq : (A *ᵥ z) ⬝ᵥ B *ᵥ (A *ᵥ z) = z ⬝ᵥ (Aᵀ * B * A) *ᵥ z := by
    calc
      _ = (B *ᵥ (A *ᵥ z)) ⬝ᵥ (A *ᵥ z) := dotProduct_comm _ _
      _ = z ⬝ᵥ Aᵀ *ᵥ (B *ᵥ (A *ᵥ z)) := (dotProduct_transpose_mulVec A z _).symm
      _ = _ := by rw [mulVec_mulVec, mulVec_mulVec]
  have hl : u ⬝ᵥ (A *ᵥ z) = (Aᵀ *ᵥ u) ⬝ᵥ z := by
    rw [← dotProduct_transpose_mulVec]
    exact dotProduct_comm z _
  rw [hq, hl]
  ring

private theorem measurable_mulVec (A : Matrix (Fin k) (Fin k) ℝ) : Measurable A.mulVec := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun z : Fin k → ℝ => ∑ j, A i j * z j)
  exact Finset.measurable_sum _ fun j _ => (measurable_const (a := A i j)).mul (measurable_pi_apply j)

/-- Every finite Wick polynomial belongs to the second-moment domain
of a centered multivariate Gaussian, including a degenerate covariance. -/
theorem gaussian_wickPoly_memLp (Q B : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → ℝ) (r : ℝ) :
    MemLp (wickPoly B u r) 2 ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) Q).map
      (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ))) := by
  let A := CFC.sqrt Q
  have hm : Continuous (wickPoly B u r) := by
    unfold wickPoly wickQuad wickLinear
    fun_prop
  rw [gaussian_map_sqrt Q]
  apply (memLp_map_measure_iff hm.aestronglyMeasurable (measurable_mulVec A).aemeasurable).mpr
  have he : wickPoly B u r ∘ A.mulVec =
      wickPoly (Aᵀ * B * A) (Aᵀ *ᵥ u) (r + (Aᵀ * B * A).trace - B.trace) :=
    funext (wickPoly_mulVec A B u r)
  rw [he]
  exact wickPoly_mem _ _ _

private lemma vecSquare_mulVec_sqrt (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Q.PosSemidef) (z : Fin k → ℝ) :
    (∑ i, ((CFC.sqrt Q) *ᵥ z) i ^ 2) = z ⬝ᵥ Q *ᵥ z := by
  let A := CFC.sqrt Q
  have hs : Aᵀ = A := (conjTranspose_eq_transpose_of_trivial A).symm.trans
    (CFC.sqrt_nonneg Q).isSelfAdjoint
  change (∑ i, (A *ᵥ z) i ^ 2) = _
  rw [show (∑ i, (A *ᵥ z) i ^ 2) = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) by simp [dotProduct, pow_two],
    ← dotProduct_transpose_mulVec, hs, mulVec_mulVec, show A * A = Q from CFC.sqrt_mul_sqrt_self _ hQ.nonneg]

private lemma matrixSquare_mul_sqrt (Q B : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosSemidef)
    (C : ℝ) (hbound : ∀ z, z ⬝ᵥ Q *ᵥ z ≤ C * ∑ i, z i ^ 2) :
    (∑ i, ∑ j, (CFC.sqrt Q * B) i j ^ 2) ≤ C * ∑ i, ∑ j, B i j ^ 2 := by
  let A := CFC.sqrt Q
  change (∑ i, ∑ j, (A * B) i j ^ 2) ≤ _
  calc
    _ = ∑ j, ∑ i, (A * B) i j ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, C * ∑ i, B i j ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have h := (vecSquare_mulVec_sqrt Q hQ (fun i => B i j)).trans_le (hbound (fun i => B i j))
      simpa only [Matrix.mul_apply, mulVec, dotProduct] using h
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- The white polynomial square is controlled by the covariance operator
bound, the Hilbert–Schmidt coefficient, and its shifted scalar coefficient. -/
theorem gaussian_wickSquare_bound (Q B : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosSemidef)
    (hB : Bᵀ = B) (u : Fin k → ℝ) (r C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z, z ⬝ᵥ Q *ᵥ z ≤ C * ∑ i, z i ^ 2) :
    (∫ x, wickPoly B u r x ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) Q).map
        (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ))) ≤
      2 * C ^ 2 * (∑ i, ∑ j, B i j ^ 2) + C * (∑ i, u i ^ 2) +
        (r + (B * Q).trace - B.trace) ^ 2 := by
  let A := CFC.sqrt Q
  let B' := A * B * A
  let u' := A *ᵥ u
  let r' := r + B'.trace - B.trace
  have hs : Aᵀ = A := (conjTranspose_eq_transpose_of_trivial A).symm.trans
    (CFC.sqrt_nonneg Q).isSelfAdjoint
  have hB' : B'ᵀ = B' := by simp [B', Matrix.transpose_mul, hs, hB, mul_assoc]
  have ht : B'.trace = (B * Q).trace := by
    change (A * B * A).trace = (B * Q).trace
    rw [Matrix.trace_mul_cycle, show A * A = Q from CFC.sqrt_mul_sqrt_self _ hQ.nonneg,
      Matrix.trace_mul_comm]
  have he (z : Fin k → ℝ) : wickPoly B u r (A *ᵥ z) = wickPoly B' u' r' z := by
    simpa only [hs] using wickPoly_mulVec A B u r z
  have hmeas : Measurable fun x : Fin k → ℝ => wickPoly B u r x ^ 2 := by
    unfold wickPoly wickQuad wickLinear
    fun_prop
  have hA := measurable_mulVec A
  rw [gaussian_map_sqrt Q, integral_map hA.aemeasurable hmeas.aestronglyMeasurable]
  change (∫ z, wickPoly B u r (A *ᵥ z) ^ 2 ∂gaussLaw 0) ≤ _
  simp_rw [he]
  have hsym : ∀ i j, B' i j = B' j i := fun i j => congrFun (congrFun hB' j) i
  rw [wickPoly_sq (fun i j => B' i j) u' r' hsym, show r' = r + (B * Q).trace - B.trace by dsimp only [r']; rw [ht]]
  have hu : (∑ i, u' i ^ 2) ≤ C * ∑ i, u i ^ 2 := by
    change (∑ i, ((CFC.sqrt Q) *ᵥ u) i ^ 2) ≤ _
    rw [vecSquare_mulVec_sqrt Q hQ]
    exact hbound u
  have hleft := matrixSquare_mul_sqrt Q B hQ C hbound
  have hright :
      (∑ i, ∑ j, B' i j ^ 2) ≤ C * ∑ i, ∑ j, (A * B) i j ^ 2 := by
    have h := matrixSquare_mul_sqrt Q (A * B)ᵀ hQ C hbound
    change (∑ i, ∑ j, (A * (A * B)ᵀ) i j ^ 2) ≤ C * ∑ i, ∑ j, ((A * B)ᵀ) i j ^ 2 at h
    have hbt : A * (A * B)ᵀ = B'ᵀ := by
      rw [hB']
      change A * (A * B)ᵀ = A * B * A
      rw [Matrix.transpose_mul, hs, hB, mul_assoc]
    rw [hbt] at h
    simp only [Matrix.transpose_apply] at h
    rw [Finset.sum_comm (f := fun i j => B' i j ^ 2),
      Finset.sum_comm (f := fun i j => (A * B) i j ^ 2)]
    exact h
  have hquad := hright.trans (mul_le_mul_of_nonneg_left hleft hC)
  nlinarith only [hquad, hu]

end QG.Scalar.Geometry.PriorGaussian
