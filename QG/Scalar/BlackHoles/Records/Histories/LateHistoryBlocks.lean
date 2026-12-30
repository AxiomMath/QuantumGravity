import QG.Scalar.BlackHoles.Records.Histories.HistoryParents
import QG.Scalar.BlackHoles.Records.Histories.MatrixInstrument
import Mathlib.Algebra.Order.Chebyshev

/-! Finite end-block trace estimates for the late record bound. -/

noncomputable section
open scoped Classical Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

section MatrixBounds

variable {ι : Type*} [Fintype ι]

private theorem lateFrobenius_sq (X : Matrix ι ι ℂ) : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

private theorem tracePair_real_le_frobenius (T X : Matrix ι ι ℂ) :
    (Matrix.trace (T * X)).re ≤ ‖T‖ * ‖X‖ := by
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, ‖T i j‖ * ‖X j i‖ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (Complex.re_le_norm _).trans_eq (norm_mul _ _)
    _ = ∑ p : ι × ι, ‖T p.1 p.2‖ * ‖X p.2 p.1‖ :=
      (Fintype.sum_prod_type (fun p : ι × ι => ‖T p.1 p.2‖ * ‖X p.2 p.1‖)).symm
    _ ≤ Real.sqrt (∑ p : ι × ι, ‖T p.1 p.2‖ ^ 2) *
        Real.sqrt (∑ p : ι × ι, ‖X p.2 p.1‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      change Real.sqrt (∑ i, ∑ j, ‖T i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖X j i‖ ^ 2) = _
      rw [Finset.sum_comm (f := fun i j => ‖X j i‖ ^ 2), ← lateFrobenius_sq, ← lateFrobenius_sq,
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

variable [DecidableEq ι]

private theorem frobenius_le_sqrt_card_of_opNorm_le_one (T : Matrix ι ι ℂ)
    (hT : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T‖ ≤ 1) :
    ‖T‖ ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  have hcol (j : ι) : (∑ i, ‖T i j‖ ^ 2) ≤ 1 := by
    let v : EuclideanSpace ℂ ι := PiLp.single 2 j 1
    let a := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T
    have hv : ‖v‖ = 1 := by simp [v]
    have he : a v = (WithLp.toLp 2 (T.col j) : EuclideanSpace ℂ ι) := by
      change WithLp.toLp 2 (T *ᵥ WithLp.ofLp v) = _
      rw [show WithLp.ofLp v = Pi.single j 1 by simp [v], Matrix.mulVec_single_one]
    have hn : ‖a v‖ ≤ 1 := by
      simpa only [hv, mul_one] using (a.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg v))
    rw [he] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [EuclideanSpace.norm_sq_eq, one_pow] at hs
    exact hs
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [lateFrobenius_sq, Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_comm]
  simpa using (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcol j)

/-- The finite dual trace norm is bounded by the Frobenius norm times the
square root of the matrix dimension. -/
theorem matrixTraceNorm_le_sqrt_card_mul_frobenius (X : Matrix ι ι ℂ) :
    matrixTraceNorm X ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖X‖ := by
  obtain ⟨T, hT, hpair⟩ := matrixTraceNorm_exists_test X
  rw [← hpair]
  exact (tracePair_real_le_frobenius T X).trans
    (mul_le_mul_of_nonneg_right (frobenius_le_sqrt_card_of_opNorm_le_one T hT) (norm_nonneg _))

end MatrixBounds

private theorem blockAverage_mono {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ)
    (h : ∀ z, f z ≤ g z) : realAverage f ≤ realAverage g := by
  simp only [realAverage_formula]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (Nat.cast_nonneg _)

private theorem blockAverage_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    realAverage (fun z => c * f z) = c * realAverage f := by
  simp only [realAverage_formula, ← Finset.mul_sum, mul_div_assoc]

private theorem blockAverage_sum {Ω e : Type*} [Fintype Ω] (E : Finset e) (f : Ω → e → ℝ) :
    realAverage (fun z => ∑ j ∈ E, f z j) = ∑ j ∈ E, realAverage (fun z => f z j) := by
  simp only [realAverage_formula]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- The mean square of the sum of the end-block trace norms is bounded by the
number of blocks times the sum of their dimension-scaled Frobenius second moments. -/
theorem realAverage_sq_sum_matrixTraceNorm_le {Ω e : Type*} [Fintype Ω] (E : Finset e)
    {ι : e → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (X : Ω → (j : e) → Matrix (ι j) (ι j) ℂ) :
    realAverage (fun z => (∑ j ∈ E, matrixTraceNorm (X z j)) ^ 2) ≤
      (E.card : ℝ) * ∑ j ∈ E, (Fintype.card (ι j) : ℝ) * realAverage (fun z => ‖X z j‖ ^ 2) := by
  have hblock (z : Ω) (j : e) : matrixTraceNorm (X z j) ^ 2 ≤
      (Fintype.card (ι j) : ℝ) * ‖X z j‖ ^ 2 := by
    have h := pow_le_pow_left₀ (matrixTraceNorm_nonneg _)
      (matrixTraceNorm_le_sqrt_card_mul_frobenius (X z j)) 2
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using h
  calc
    _ ≤ realAverage (fun z => (E.card : ℝ) * ∑ j ∈ E,
        (Fintype.card (ι j) : ℝ) * ‖X z j‖ ^ 2) :=
      blockAverage_mono _ _ fun z =>
        (sq_sum_le_card_mul_sum_sq (s := E) (f := fun j => matrixTraceNorm (X z j))).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hblock z j) (Nat.cast_nonneg _))
    _ = _ := by
      rw [blockAverage_mul, blockAverage_sum]
      simp_rw [blockAverage_mul]

/-- End-level specialization for the actual finite history matrices and the
uniform draw measure. The factor on each block is its actual dimension. -/
theorem selectedHistoryMatrix_traceNorm_secondMoment_le
    {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
    (E : Finset ℕ) (S : Finset (Path t)) (m : ℕ)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    realAverage (fun z => (∑ e ∈ E, matrixTraceNorm (selectedHistoryMatrix t z S m e X)) ^ 2) ≤
      (E.card : ℝ) * ∑ e ∈ E, (D d R e : ℝ) *
        realAverage (fun z => ‖selectedHistoryMatrix t z S m e X‖ ^ 2) := by
  simpa only [Fintype.card_fin] using
    (realAverage_sq_sum_matrixTraceNorm_le (ι := fun e => Fin (D d R e)) E
      (fun z e => selectedHistoryMatrix t z S m e X))

end QG.Scalar.Records
