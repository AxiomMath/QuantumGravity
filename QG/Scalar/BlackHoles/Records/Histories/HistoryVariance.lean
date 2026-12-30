import QG.Scalar.BlackHoles.Records.Histories.PathDiscrepancy
import QG.Scalar.BlackHoles.Records.Histories.MixerCross

/-! Finite-design variance and the cancellation of a shared second-moment term. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ]

private theorem historyFrobenius_sub_sq [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * (Matrix.trace (A * Bᴴ)).re + ‖B‖ ^ 2 := by
  have hconj : Matrix.trace (B * Aᴴ) = conj (Matrix.trace (A * Bᴴ)) := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have h := congrArg Complex.re (plateTrace_frobenius_sq (A - B))
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    plateTrace_frobenius_sq, hconj, Complex.sub_re, Complex.ofReal_re, Complex.conj_re] at h
  linarith

private theorem historyAverage_trace_mul [DecidableEq ι]
    (T : Ω → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    uniformAverage (fun z => Matrix.trace (T z * B)) =
      Matrix.trace (uniformMatrixAverage T * B) := by
  have havg : uniformMatrixAverage T = (Fintype.card Ω : ℂ)⁻¹ • ∑ z, T z := by
    ext i j
    simp only [uniformMatrixAverage, Matrix.of_apply, uniformAverage, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul]
  rw [havg, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum, uniformAverage,
    smul_eq_mul]

private theorem historyRealAverage_re (f : Ω → ℂ) :
    realAverage (fun z => (f z).re) = (uniformAverage f).re := by
  rw [realAverage_formula, uniformAverage, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, div_eq_inv_mul]

/-- Centering a finite matrix ensemble removes precisely the squared
Frobenius norm of its uniform mean. -/
theorem uniformMatrixAverage_frobenius_variance [DecidableEq ι] [Nonempty Ω]
    (T : Ω → Matrix ι ι ℂ) :
    realAverage (fun z => ‖T z - uniformMatrixAverage T‖ ^ 2) =
      realAverage (fun z => ‖T z‖ ^ 2) - ‖uniformMatrixAverage T‖ ^ 2 := by
  let B := uniformMatrixAverage T
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  have hcross : (∑ z, (Matrix.trace (T z * Bᴴ)).re) / (Fintype.card Ω : ℝ) = ‖B‖ ^ 2 := by
    rw [← realAverage_formula, historyRealAverage_re, historyAverage_trace_mul]
    change (Matrix.trace (B * Bᴴ)).re = ‖B‖ ^ 2
    rw [plateTrace_frobenius_sq, Complex.ofReal_re]
  change realAverage (fun z => ‖T z - B‖ ^ 2) =
    realAverage (fun z => ‖T z‖ ^ 2) - ‖B‖ ^ 2
  simp_rw [historyFrobenius_sub_sq, realAverage_formula, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_div, sub_div]
  rw [mul_div_cancel_left₀ _ hcard, mul_div_assoc, hcross]
  ring

/-- If the raw second-moment bound separates a contribution equal to the
squared norm of the mean, only the remainder bounds the centered moment. -/
theorem uniformMatrixAverage_frobenius_variance_le_of_shared_term [DecidableEq ι] [Nonempty Ω]
    (T : Ω → Matrix ι ι ℂ) {shared remainder : ℝ}
    (hmean : ‖uniformMatrixAverage T‖ ^ 2 = shared)
    (hsecond : realAverage (fun z => ‖T z‖ ^ 2) ≤ shared + remainder) :
    realAverage (fun z => ‖T z - uniformMatrixAverage T‖ ^ 2) ≤ remainder := by
  rw [uniformMatrixAverage_frobenius_variance, hmean]
  exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hsecond)

/-- The two reductions of a rectangular pure column have equal purity. -/
theorem rectangular_gram_frobenius_sq (M : Matrix ι κ ℂ) :
    ‖Mᴴ * M‖ ^ 2 = ‖M * Mᴴ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← plateTrace_frobenius_sq, ← plateTrace_frobenius_sq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Mᴴ]
  simp only [Matrix.mul_assoc]

end QG.Scalar.Records
