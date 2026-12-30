import QG.Scalar.BlackHoles.Records.Histories.MatrixInstrument
import QG.Scalar.BlackHoles.Records.Histories.PlateMoment

/-! Late-record input entries obtained by tracing the rectangular initial columns. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder Matrix MatrixOrder

namespace QG.Scalar.Records

section TraceNormOrder
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inputTraceNorm_sub_le (X Y : Matrix ι ι ℂ) :
    matrixTraceNorm (X - Y) ≤ matrixTraceNorm X + matrixTraceNorm Y := by
  obtain ⟨T, hT, h⟩ := matrixTraceNorm_exists_test (X - Y)
  have hY := matrixTraceNorm_real_pair_le Y (-T) (by rwa [norm_neg])
  rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hY
  rw [← h, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_eq_add_neg]
  exact add_le_add (matrixTraceNorm_real_pair_le X T hT) hY

private theorem inputPosSemidef_factor (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, ρ = B * Bᴴ := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  exact ⟨Aᴴ, by simpa [Matrix.star_eq_conjTranspose] using hA⟩

end TraceNormOrder

open scoped Matrix.Norms.Frobenius

section RectangularBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem inputFrobenius_sq (A : Matrix ι κ ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

private theorem inputTrace_re_le_frobenius (A B : Matrix ι κ ℂ) :
    (Matrix.trace (A * Bᴴ)).re ≤ ‖A‖ * ‖B‖ := by
  calc
    _ ≤ ∑ i : ι, ∑ j : κ, ‖A i j‖ * ‖B i j‖ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    _ = ∑ p : ι × κ, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
      (Fintype.sum_prod_type (fun p : ι × κ => ‖A p.1 p.2‖ * ‖B p.1 p.2‖)).symm
    _ ≤ Real.sqrt (∑ p : ι × κ, ‖A p.1 p.2‖ ^ 2) *
        Real.sqrt (∑ p : ι × κ, ‖B p.1 p.2‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      change Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) = _
      rw [← inputFrobenius_sq, ← inputFrobenius_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

variable [DecidableEq ι]

private theorem inputFrobenius_mul_le_of_opNorm_le_one (T : Matrix ι ι ℂ) (A : Matrix ι κ ℂ)
    (hT : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T‖ ≤ 1) : ‖T * A‖ ≤ ‖A‖ := by
  have hcol (j : κ) : (∑ i, ‖(T * A) i j‖ ^ 2) ≤ ∑ i, ‖A i j‖ ^ 2 := by
    let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (A.col j)
    let a := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T
    have he : a v = (WithLp.toLp 2 ((T * A).col j) : EuclideanSpace ℂ ι) := by
      change WithLp.toLp 2 (T *ᵥ A.col j) = _
      rw [← Matrix.col_mul_eq_mulVec_col]
    have hn : ‖a v‖ ≤ ‖v‖ := (a.le_opNorm v).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg v))
    rw [he] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hs
    exact hs
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [inputFrobenius_sq, inputFrobenius_sq,
    Finset.sum_comm (f := fun i j => ‖(T * A) i j‖ ^ 2),
    Finset.sum_comm (f := fun i j => ‖A i j‖ ^ 2)]
  exact Finset.sum_le_sum fun j _ => hcol j

/-- The dual trace norm of a product of rectangular columns is bounded by
the product of their Frobenius norms. -/
theorem matrixTraceNorm_mul_conjTranspose_le (A B : Matrix ι κ ℂ) :
    matrixTraceNorm (A * Bᴴ) ≤ ‖A‖ * ‖B‖ := by
  obtain ⟨T, hT, hp⟩ := matrixTraceNorm_exists_test (A * Bᴴ)
  rw [← hp, ← Matrix.mul_assoc]
  exact (inputTrace_re_le_frobenius (T * A) B).trans
    (mul_le_mul_of_nonneg_right (inputFrobenius_mul_le_of_opNorm_le_one T A hT) (norm_nonneg _))

/-- For a positive semidefinite matrix the dual trace norm is its real trace. -/
theorem matrixTraceNorm_eq_trace_re_of_posSemidef (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) :
    matrixTraceNorm ρ = ρ.trace.re := by
  apply le_antisymm
  · obtain ⟨B, hB⟩ := inputPosSemidef_factor ρ hρ
    have h := matrixTraceNorm_mul_conjTranspose_le B B
    rw [← hB, ← pow_two] at h
    have ht := congrArg Complex.re (plateTrace_frobenius_sq B)
    rw [Complex.ofReal_re, ← hB] at ht
    exact h.trans_eq ht.symm
  · have h := matrixTrace_abs_le_traceNorm ρ
    obtain ⟨hreal, himag⟩ := Complex.nonneg_iff.mp hρ.trace_nonneg
    have ht : ρ.trace = (ρ.trace.re : ℂ) := Complex.ext rfl himag.symm
    rwa [ht, Complex.norm_of_nonneg hreal] at h

end RectangularBounds

section InputEntries

variable {ι κ a : Type*} [Fintype ι] [Fintype κ] [DecidableEq a]

/-- The initial matrix entry after subtracting the trace-one reference state
on equal input labels. -/
def historyInputEntry (V : a → Matrix ι κ ℂ) (ρ : Matrix ι ι ℂ) (i j : a) : Matrix ι ι ℂ :=
  V i * (V j)ᴴ - if i = j then ρ else 0

/-- Hilbert–Schmidt orthonormal columns give traceless centered input entries. -/
theorem historyInputEntry_trace (V : a → Matrix ι κ ℂ) (ρ : Matrix ι ι ℂ) (hρ : ρ.trace = 1)
    (hV : ∀ i j, ((V j)ᴴ * V i).trace = if i = j then 1 else 0) (i j : a) :
    (historyInputEntry V ρ i j).trace = 0 := by
  rw [historyInputEntry, Matrix.trace_sub, Matrix.trace_mul_comm (V i), hV]
  split_ifs <;> simp [hρ]

/-- Frobenius contractions give trace norm at most two after subtracting a
positive trace-one reference state on the diagonal. -/
theorem historyInputEntry_traceNorm_le_two [DecidableEq ι] (V : a → Matrix ι κ ℂ)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hV : ∀ i, ‖V i‖ ≤ 1) (i j : a) : matrixTraceNorm (historyInputEntry V ρ i j) ≤ 2 := by
  have hprod : matrixTraceNorm (V i * (V j)ᴴ) ≤ 1 :=
    (matrixTraceNorm_mul_conjTranspose_le (V i) (V j)).trans (by
      simpa only [mul_one] using mul_le_mul (hV i) (hV j) (norm_nonneg (V j)) zero_le_one)
  have href : matrixTraceNorm (if i = j then ρ else 0) ≤ 1 := by
    by_cases hij : i = j
    · simp [hij, matrixTraceNorm_eq_trace_re_of_posSemidef ρ hρ, htrace]
    · simp [hij, matrixTraceNorm_eq_trace_re_of_posSemidef (0 : Matrix ι ι ℂ) Matrix.PosSemidef.zero]
  unfold historyInputEntry
  exact (inputTraceNorm_sub_le _ _).trans ((add_le_add hprod href).trans_eq (by norm_num))

/-- Hilbert–Schmidt orthonormality alone gives the necessary Frobenius bounds
as well as the zero trace of each centered entry. -/
theorem historyInputEntry_trace_and_traceNorm_le_two [DecidableEq ι] (V : a → Matrix ι κ ℂ)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hV : ∀ i j, ((V j)ᴴ * V i).trace = if i = j then 1 else 0) (i j : a) :
    (historyInputEntry V ρ i j).trace = 0 ∧ matrixTraceNorm (historyInputEntry V ρ i j) ≤ 2 := by
  have hcols (k : a) : ‖V k‖ ≤ 1 := by
    have hd := hV k k
    rw [ite_eq_left rfl, Matrix.trace_mul_comm] at hd
    have hnorm := plateTrace_frobenius_sq (V k)
    rw [hd] at hnorm
    have hs := congrArg Complex.re hnorm
    rw [Complex.one_re, Complex.ofReal_re] at hs
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hs.ge)
  exact ⟨historyInputEntry_trace V ρ htrace hV i j,
    historyInputEntry_traceNorm_le_two V ρ hρ htrace hcols i j⟩

end InputEntries

end QG.Scalar.Records
