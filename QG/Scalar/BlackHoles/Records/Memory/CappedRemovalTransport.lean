import QG.Scalar.BlackHoles.Records.Memory.CappedNumberRemoval

/-! The finite removal array pays for arbitrary errors in ordinary occupation columns. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.RecordTape Witness Recognition

variable {I : Type} [Fintype I]

/-- The number cap bounds the squared Hilbert norm of the entire removal
array, for every vector in the capped number space. -/
theorem cappedRemoval_mass_le (N : ℕ) (v : (Register (CappedNumberString I N)).E) :
    ∑ a : CappedRemovalIndex I N, ‖cappedRemovalColumn N v a‖ ^ 2 ≤
      (N : ℝ) * ‖v‖ ^ 2 := by
  have hdiag (z : (Register I).E) (i : I) : ((1 : Op (Register I)) z).ofLp i = 1 * z.ofLp i := by
    rw [one_apply_eq_self, one_mul]
  have hform := congrArg Complex.re (cappedNumberPrice_eq_removal_sum N (1 : Op (Register I)) v)
  rw [Complex.re_sum] at hform
  simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] at hform
  rw [← hform, cappedNumberPrice_diagonal N _ (fun _ => 1) hdiag]
  simp only [mul_one, sum_apply, smul_apply, inner_sum, inner_smul_right, diag, mu,
    ScalarModel.outer, InnerProductSpace.rankOne_apply, Complex.re_sum]
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← inner_conj_symm v (ket a)]
  simp only [ket, EuclideanSpace.basisFun_inner, ← Complex.ofReal_natCast, ← Complex.ofReal_sum]
  have hsq : ((v.ofLp a) * conj (v.ofLp a)).re = ‖v.ofLp a‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Complex.re_ofReal_mul, hsq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.property) (sq_nonneg _)

/-- The rotation preserves the cap bound. Applying the heat factor then
costs its squared operator norm, uniformly in the number of modes. -/
theorem cappedRemoval_weighted_le (N : ℕ) (U : Unitary (Register I) (Register I))
    (S : Op (Register I)) (v : (Register (CappedNumberString I N)).E) :
    ∑ a : CappedRemovalIndex I N, ‖S (U (cappedRemovalColumn N v a))‖ ^ 2 ≤
      ‖S‖ ^ 2 * (N : ℝ) * ‖v‖ ^ 2 := by
  calc
    _ ≤ ∑ a : CappedRemovalIndex I N, ‖S‖ ^ 2 * ‖cappedRemovalColumn N v a‖ ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [U.norm_map] using
        (S.le_opNorm (U (cappedRemovalColumn N v a)))) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (cappedRemoval_mass_le N v) (sq_nonneg _)

end QG.Scalar.Records
