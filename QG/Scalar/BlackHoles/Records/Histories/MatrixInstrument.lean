import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Trace-norm contraction for a finite family of rectangular Kraus maps. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator

namespace QG.Scalar.Records

section TraceNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The dual trace norm of a square complex matrix, using the real part of the
trace pairing on the closed unit ball for Mathlib's L² operator norm. -/
def matrixTraceNorm (X : Matrix ι ι ℂ) : ℝ :=
  sSup ((fun T : Matrix ι ι ℂ => (Matrix.trace (T * X)).re) '' Metric.closedBall 0 1)

omit [DecidableEq ι] in
private theorem matrixTracePair_continuous (X : Matrix ι ι ℂ) :
    Continuous (fun T : Matrix ι ι ℂ => (Matrix.trace (T * X)).re) :=
  Complex.continuous_re.comp
    ((Matrix.traceLinearMap ι ℂ ℂ).continuous_of_finiteDimensional.comp (continuous_id.mul continuous_const))

private theorem matrixTraceNorm_pair_bdd (X : Matrix ι ι ℂ) :
    BddAbove ((fun T : Matrix ι ι ℂ => (Matrix.trace (T * X)).re) '' Metric.closedBall 0 1) :=
  ((isCompact_closedBall (0 : Matrix ι ι ℂ) 1).image (matrixTracePair_continuous X)).bddAbove

private theorem matrixTraceNorm_memBall {T : Matrix ι ι ℂ} :
    T ∈ Metric.closedBall (0 : Matrix ι ι ℂ) 1 ↔ ‖T‖ ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]

/-- Every operator-norm contraction gives a lower bound through the real trace pairing. -/
theorem matrixTraceNorm_real_pair_le (X T : Matrix ι ι ℂ) (hT : ‖T‖ ≤ 1) :
    (Matrix.trace (T * X)).re ≤ matrixTraceNorm X :=
  le_csSup (matrixTraceNorm_pair_bdd X) ⟨T, matrixTraceNorm_memBall.mpr hT, rfl⟩

theorem matrixTraceNorm_nonneg (X : Matrix ι ι ℂ) : 0 ≤ matrixTraceNorm X := by
  simpa using matrixTraceNorm_real_pair_le X 0 (by simp)

private theorem matrixTraceNorm_le_of_forall_test (X : Matrix ι ι ℂ) {b : ℝ}
    (h : ∀ T : Matrix ι ι ℂ, ‖T‖ ≤ 1 → (Matrix.trace (T * X)).re ≤ b) :
    matrixTraceNorm X ≤ b := by
  apply csSup_le
  · exact ⟨_, 0, matrixTraceNorm_memBall.mpr (by simp), rfl⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact h T (matrixTraceNorm_memBall.mp hT)

/-- A finite-dimensional dual trace norm is realized by a contraction. -/
theorem matrixTraceNorm_exists_test (X : Matrix ι ι ℂ) :
    ∃ T : Matrix ι ι ℂ, ‖T‖ ≤ 1 ∧ (Matrix.trace (T * X)).re = matrixTraceNorm X := by
  have h0 : (0 : Matrix ι ι ℂ) ∈ Metric.closedBall (0 : Matrix ι ι ℂ) 1 :=
    matrixTraceNorm_memBall.mpr (by simp)
  obtain ⟨T, hT, hmax⟩ := (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).exists_isMaxOn
    ⟨0, h0⟩ (matrixTracePair_continuous X).continuousOn
  have hgreat : IsGreatest
      ((fun T : Matrix ι ι ℂ => (Matrix.trace (T * X)).re) '' Metric.closedBall 0 1)
      (Matrix.trace (T * X)).re := by
    refine ⟨⟨T, hT, rfl⟩, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    exact hmax hU
  exact ⟨T, matrixTraceNorm_memBall.mp hT, hgreat.csSup_eq.symm⟩

/-- The absolute trace pairing gives the same lower bound as the real pairing,
by rotating the test contraction by a unit-modulus scalar. -/
theorem matrixTraceNorm_abs_pair_le (X T : Matrix ι ι ℂ) (hT : ‖T‖ ≤ 1) :
    ‖Matrix.trace (T * X)‖ ≤ matrixTraceNorm X := by
  let z := Matrix.trace (T * X)
  by_cases hz : z = 0
  · simpa only [← show z = Matrix.trace (T * X) from rfl, hz, norm_zero] using matrixTraceNorm_nonneg X
  · let a : ℂ := conj z / (‖z‖ : ℝ)
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have ha : ‖a‖ = 1 := by
      simp only [a, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self hn]
    have he : a * z = (‖z‖ : ℝ) := by
      calc
        _ = (z * conj z) / (‖z‖ : ℝ) := by dsimp only [a]; ring
        _ = _ := by
          rw [Complex.mul_conj', pow_two, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn)]
    have hb : ‖a • T‖ ≤ 1 := by rwa [norm_smul, ha, one_mul]
    have h := matrixTraceNorm_real_pair_le X (a • T) hb
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← show z = Matrix.trace (T * X) from rfl,
      he, Complex.ofReal_re] at h
    exact h

/-- The same dual norm expressed as a supremum of absolute trace pairings. -/
theorem matrixTraceNorm_eq_abs_sup (X : Matrix ι ι ℂ) :
    matrixTraceNorm X =
      sSup ((fun T : Matrix ι ι ℂ => ‖Matrix.trace (T * X)‖) '' Metric.closedBall 0 1) := by
  have hbound : BddAbove
      ((fun T : Matrix ι ι ℂ => ‖Matrix.trace (T * X)‖) '' Metric.closedBall 0 1) := by
    refine ⟨matrixTraceNorm X, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact matrixTraceNorm_abs_pair_le X T (matrixTraceNorm_memBall.mp hT)
  obtain ⟨T, hT, ht⟩ := matrixTraceNorm_exists_test X
  refine le_antisymm ((ht.ge.trans (Complex.re_le_norm _)).trans (le_csSup hbound
    ⟨T, matrixTraceNorm_memBall.mpr hT, rfl⟩)) ?_
  refine csSup_le ⟨_, T, matrixTraceNorm_memBall.mpr hT, rfl⟩ ?_
  rintro _ ⟨U, hU, rfl⟩
  exact matrixTraceNorm_abs_pair_le X U (matrixTraceNorm_memBall.mp hU)

private theorem matrixOperatorNorm_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem matrixTrace_abs_le_traceNorm (X : Matrix ι ι ℂ) : ‖Matrix.trace X‖ ≤ matrixTraceNorm X := by
  simpa only [one_mul] using matrixTraceNorm_abs_pair_le X 1 (matrixOperatorNorm_one_le ι)

theorem matrixTraceNorm_sum_le {o : Type*} (q : Finset o) (X : o → Matrix ι ι ℂ) :
    matrixTraceNorm (∑ i ∈ q, X i) ≤ ∑ i ∈ q, matrixTraceNorm (X i) := by
  refine matrixTraceNorm_le_of_forall_test _ fun T hT => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => matrixTraceNorm_real_pair_le (X i) T hT

theorem matrixTraceNorm_smul_le (a : ℂ) (X : Matrix ι ι ℂ) :
    matrixTraceNorm (a • X) ≤ ‖a‖ * matrixTraceNorm X := by
  refine matrixTraceNorm_le_of_forall_test _ fun T hT => ?_
  calc
    _ ≤ ‖Matrix.trace (T * (a • X))‖ := Complex.re_le_norm _
    _ = ‖a‖ * ‖Matrix.trace (T * X)‖ := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (matrixTraceNorm_abs_pair_le X T hT) (norm_nonneg _)

end TraceNorm

section Instrument

variable {o ι : Type*} {κ : o → Type*}
variable [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
variable [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- Direct sum of a family of rectangular maps with a common input. -/
def matrixInstrumentStack (K : ∀ i, Matrix (κ i) ι ℂ) : Matrix (Σ i, κ i) ι ℂ :=
  Matrix.of fun b j => K b.1 b.2 j

omit [DecidableEq o] [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
/-- The Gram matrix of the direct sum is the sum of the individual Gram matrices. -/
theorem matrixInstrumentStack_gram (K : ∀ i, Matrix (κ i) ι ℂ) :
    (matrixInstrumentStack K)ᴴ * matrixInstrumentStack K = ∑ i, (K i)ᴴ * K i := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matrixInstrumentStack, Matrix.of_apply,
    Matrix.sum_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
private theorem matrixInstrumentStack_block_mul (K : ∀ i, Matrix (κ i) ι ℂ)
    (T : ∀ i, Matrix (κ i) (κ i) ℂ) :
    Matrix.blockDiagonal' T * matrixInstrumentStack K = matrixInstrumentStack (fun i => T i * K i) := by
  ext b j
  obtain ⟨i, b⟩ := b
  simp only [Matrix.mul_apply, matrixInstrumentStack, Matrix.of_apply, ← Finset.univ_sigma_univ,
    Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun c _ => by rw [Matrix.blockDiagonal'_apply_ne _ _ _ hi'.symm, zero_mul]
  · simp

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
/-- Compressing a block diagonal test through the direct sum gives the sum of
the pulled-back tests on the common input. -/
theorem matrixInstrumentStack_pullback (K : ∀ i, Matrix (κ i) ι ℂ)
    (T : ∀ i, Matrix (κ i) (κ i) ℂ) :
    (matrixInstrumentStack K)ᴴ * Matrix.blockDiagonal' T * matrixInstrumentStack K =
      ∑ i, (K i)ᴴ * T i * K i := by
  rw [Matrix.mul_assoc, matrixInstrumentStack_block_mul]
  ext p q
  simp only [Matrix.mul_assoc, Matrix.mul_apply, Matrix.conjTranspose_apply, matrixInstrumentStack,
    Matrix.of_apply, Matrix.sum_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]

private theorem matrixInstrument_block_nonneg (A : ∀ i, Matrix (κ i) (κ i) ℂ)
    (hA : ∀ i, 0 ≤ A i) : 0 ≤ Matrix.blockDiagonal' A := by
  choose S hS using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i)
  have hEq : Matrix.blockDiagonal' A = (Matrix.blockDiagonal' S)ᴴ * Matrix.blockDiagonal' S := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    congr 1
    funext i
    exact hS i
  rw [hEq]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

private theorem matrixInstrument_gram_norm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (h : Aᴴ * A ≤ 1) : ‖A‖ ≤ 1 := by
  have hab := (CStarAlgebra.norm_le_one_iff_of_nonneg (Aᴴ * A)
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg).mpr h
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two] at hab
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hab

private theorem matrixInstrument_block_norm_le (T : ∀ i, Matrix (κ i) (κ i) ℂ)
    (hT : ∀ i, ‖T i‖ ≤ 1) : ‖Matrix.blockDiagonal' T‖ ≤ 1 := by
  apply matrixInstrument_gram_norm_le
  rw [← sub_nonneg, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_sub]
  refine matrixInstrument_block_nonneg _ fun i => sub_nonneg.mpr ?_
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg ((T i)ᴴ * T i)
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg).mp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
  exact (sq_le_one_iff₀ (norm_nonneg _)).mpr (hT i)

/-- A block diagonal contraction pulls back to an operator-norm contraction
through a finite family whose total Gram matrix is at most the identity. -/
theorem matrixInstrument_pullback_contraction (K : ∀ i, Matrix (κ i) ι ℂ)
    (hK : (1 - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (T : ∀ i, Matrix (κ i) (κ i) ℂ) (hT : ∀ i, ‖T i‖ ≤ 1) :
    ‖∑ i, (K i)ᴴ * T i * K i‖ ≤ 1 := by
  let A := matrixInstrumentStack K
  have hA : ‖A‖ ≤ 1 := by
    apply matrixInstrument_gram_norm_le
    rw [Matrix.le_iff, matrixInstrumentStack_gram]
    exact hK
  have hB := matrixInstrument_block_norm_le T hT
  rw [← matrixInstrumentStack_pullback]
  change ‖Aᴴ * Matrix.blockDiagonal' T * A‖ ≤ 1
  calc
    _ ≤ ‖Aᴴ * Matrix.blockDiagonal' T‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Aᴴ‖ * ‖Matrix.blockDiagonal' T‖) * ‖A‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact (mul_le_mul (mul_le_mul hA hB (norm_nonneg _) zero_le_one) hA (norm_nonneg _)
        (by norm_num : 0 ≤ (1 : ℝ) * 1)).trans_eq (by norm_num)

/-- The sum of the branch trace norms is bounded by the input trace norm for
every complex input and every trace-nonincreasing finite Kraus family. -/
theorem matrixInstrument_traceNorm_sum_le (K : ∀ i, Matrix (κ i) ι ℂ)
    (hK : (1 - ∑ i, (K i)ᴴ * K i).PosSemidef) (X : Matrix ι ι ℂ) :
    ∑ i, matrixTraceNorm (K i * X * (K i)ᴴ) ≤ matrixTraceNorm X := by
  choose T hT hpair using fun i => matrixTraceNorm_exists_test (K i * X * (K i)ᴴ)
  have h := matrixTraceNorm_real_pair_le X (∑ i, (K i)ᴴ * T i * K i)
    (matrixInstrument_pullback_contraction K hK T hT)
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← hpair i]
  congr 1
  calc
    _ = Matrix.trace ((T i * K i * X) * (K i)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((K i)ᴴ * (T i * K i * X)) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Amplifying all branches by the identity on an arbitrary finite reference
space preserves the same trace-norm bound on the joint input. -/
theorem matrixInstrument_traceNorm_sum_le_idle {r : Type*} [Fintype r] [DecidableEq r]
    (K : ∀ i, Matrix (κ i) ι ℂ) (hK : (1 - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (X : Matrix (ι × r) (ι × r) ℂ) :
    ∑ i, matrixTraceNorm ((K i ⊗ₖ (1 : Matrix r r ℂ)) * X *
      (K i ⊗ₖ (1 : Matrix r r ℂ))ᴴ) ≤ matrixTraceNorm X := by
  apply matrixInstrument_traceNorm_sum_le
  let idleIdentity : Matrix r r ℂ := 1
  let amplify : Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × r) (ι × r) ℂ :=
    (Matrix.kroneckerBilinear (R := ℂ)).flip idleIdentity
  have hGram (i : o) : (K i ⊗ₖ idleIdentity)ᴴ * (K i ⊗ₖ idleIdentity) =
      amplify ((K i)ᴴ * K i) := by
    change _ = ((K i)ᴴ * K i) ⊗ₖ idleIdentity
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    simp [idleIdentity]
  change (1 - ∑ i, (K i ⊗ₖ idleIdentity)ᴴ * (K i ⊗ₖ idleIdentity)).PosSemidef
  have hIdentity : amplify 1 = 1 := Matrix.one_kronecker_one
  simp_rw [hGram, ← map_sum, ← hIdentity, ← map_sub]
  exact hK.kronecker Matrix.PosSemidef.one

end Instrument

/-- A finite group of paths into a common output may use a different linear
combination of the inputs on each path. Coefficients of modulus at most one
preserve the bound by the sum of the input trace norms. -/
theorem matrixInstrument_traceNorm_path_combination_le
    {o ι κ a : Type*} [Fintype o] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype a]
    (K : o → Matrix κ ι ℂ) (hK : (1 - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (X : a → Matrix ι ι ℂ) (c : o → a → ℂ) (hc : ∀ i j, ‖c i j‖ ≤ 1) :
    matrixTraceNorm (∑ i, K i * (∑ j, c i j • X j) * (K i)ᴴ) ≤
      ∑ j, matrixTraceNorm (X j) := by
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  refine (matrixTraceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  calc
    _ ≤ ∑ i, matrixTraceNorm (c i j • (K i * X j * (K i)ᴴ)) := matrixTraceNorm_sum_le _ _
    _ ≤ ∑ i, matrixTraceNorm (K i * X j * (K i)ᴴ) := by
      refine Finset.sum_le_sum fun i _ => (matrixTraceNorm_smul_le _ _).trans ?_
      exact mul_le_of_le_one_left (matrixTraceNorm_nonneg _) (hc i j)
    _ ≤ _ := matrixInstrument_traceNorm_sum_le (κ := fun _ => κ) K hK (X j)

end QG.Scalar.Records
