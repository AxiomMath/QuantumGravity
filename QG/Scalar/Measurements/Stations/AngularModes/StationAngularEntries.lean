import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Basis

/-! Entry and action estimates in the Euclidean operator norm. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Summing the single-entry matrices bounds the operator norm by the number of entries
times a uniform entry bound. -/
theorem stationAngularEntries (A : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ i j, |A i j| ≤ ε) : ‖A‖ ≤ (Fintype.card ι : ℝ) ^ 2 * ε := by
  have hSingle (i j : ι) : ‖Matrix.single i j (A i j)‖ ≤ ε := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
    calc
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.single i j (A i j)) x‖ =
          |A i j| * |x j| := by
        change ‖WithLp.toLp 2 ((Matrix.single i j (A i j)).mulVec (WithLp.ofLp x))‖ = _
        rw [Matrix.single_mulVec]
        change ‖EuclideanSpace.single i (A i j * x j)‖ = _
        simp only [PiLp.norm_single, Real.norm_eq_abs, abs_mul]
      _ ≤ ε * ‖x‖ := mul_le_mul (hA i j)
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _) hε
  calc
    ‖A‖ = ‖∑ i, ∑ j, Matrix.single i j (A i j)‖ := congrArg norm (Matrix.matrix_eq_sum_single A)
    _ ≤ ∑ i, ‖∑ j, Matrix.single i j (A i j)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, ε := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => hSingle i j
    _ = (Fintype.card ι : ℝ) ^ 2 * ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, mul_assoc]

/-- Every matrix entry is bounded by the Euclidean operator norm in absolute value. -/
theorem stationAngularEntry (A : Matrix ι ι ℝ) (i j : ι) : |A i j| ≤ ‖A‖ := by
  have hColumn := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j (1 : ℝ))
  change ‖WithLp.toLp 2 (A.mulVec (Pi.single j 1))‖ ≤
    ‖A‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ at hColumn
  rw [Matrix.mulVec_single_one, PiLp.norm_single, norm_one, mul_one] at hColumn
  have hEntry : |A i j| ≤ ‖WithLp.toLp 2 (A.col j)‖ := by
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs, Matrix.col_apply] using
      PiLp.norm_apply_le (WithLp.toLp 2 (A.col j)) i
  exact hEntry.trans hColumn

/-- Squaring the operator norm estimate gives the bound on the sum of squared coordinates. -/
theorem stationAngularAction (A : Matrix ι ι ℝ) (a : ι → ℝ) :
    (∑ i, (A.mulVec a i) ^ 2) ≤ ‖A‖ ^ 2 * ∑ i, (a i) ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 a)
  change ‖WithLp.toLp 2 (A.mulVec a)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 a‖ at h
  simpa only [mul_pow, EuclideanSpace.real_norm_sq_eq, PiLp.toLp_apply] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 h

end QG.Scalar.Measurements.Stations
