import QG.Scalar.BlackHoles.Records.Histories.MatrixInstrument
import Mathlib.Analysis.Matrix.Normed

/-! Frobenius estimates from the finite matrix trace pairing. -/

noncomputable section
open scoped Classical Matrix ComplexConjugate

namespace QG.Scalar.Records

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Frobenius
open scoped Matrix.Norms.Frobenius

private theorem matrix_operator_le_frobenius (X : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ ≤ ‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let x := WithLp.ofLp v
  change ‖WithLp.toLp 2 (X *ᵥ x)‖ ≤ ‖X‖ * ‖WithLp.toLp 2 x‖
  rw [← Matrix.frobenius_norm_replicateCol (ι := Unit) (X *ᵥ x),
    ← Matrix.frobenius_norm_replicateCol (ι := Unit) x, Matrix.replicateCol_mulVec]
  exact Matrix.frobenius_norm_mul _ _

private theorem matrix_trace_star_mul_re (X : Matrix ι ι ℂ) :
    (Matrix.trace (Xᴴ * X)).re = ‖X‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Real.rpow_two]
  calc
    _ = ∑ i : ι, ∑ j : ι, ‖X j i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change (conj (X j i) * X j i).re = _
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = _ := Finset.sum_comm

/-- The Frobenius norm is dominated by the dual trace norm. -/
theorem matrixFrobenius_le_traceNorm (X : Matrix ι ι ℂ) : ‖X‖ ≤ matrixTraceNorm X := by
  by_cases hX : X = 0
  · simpa only [hX, norm_zero] using matrixTraceNorm_nonneg X
  have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  let T : Matrix ι ι ℂ := ((‖X‖⁻¹ : ℝ) : ℂ) • Xᴴ
  have hc : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T‖ ≤ 1 := by
    apply (matrix_operator_le_frobenius T).trans
    dsimp only [T]
    rw [norm_smul, Matrix.frobenius_norm_conjTranspose, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  have hp := matrixTraceNorm_real_pair_le X T hc
  have hpair : (Matrix.trace (T * X)).re = ‖X‖ := by
    dsimp only [T]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, matrix_trace_star_mul_re, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]
  exact hpair ▸ hp

end Frobenius

/-- The dual trace norm is homogeneous under a nonnegative real scaling. -/
theorem matrixTraceNorm_real_smul (r : ℝ) (hr : 0 ≤ r) (X : Matrix ι ι ℂ) :
    matrixTraceNorm (r • X) = r * matrixTraceNorm X := by
  apply le_antisymm
  · have h := matrixTraceNorm_smul_le (r : ℂ) X
    simpa only [Complex.coe_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using h
  · obtain ⟨T, hT, hpair⟩ := matrixTraceNorm_exists_test X
    have h := matrixTraceNorm_real_pair_le (r • X) T hT
    rwa [Matrix.mul_smul, Matrix.trace_smul, ← Complex.coe_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hpair] at h

end QG.Scalar.Records
