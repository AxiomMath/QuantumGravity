import QG.Scalar.Measurements.NullFaces.Operators.FaceCubicSelectedCut

/-! The finite-row consequence of the real Hilbert–Schmidt bound in the
localized Green pairing. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {ι κ : Type*} [Fintype ι]

private theorem faceAdjointRows_sq_le (A : V →L[ℝ] E) (b : HilbertBasis κ ℝ V)
    (u : ι → E) (hu : Orthonormal ℝ u) (hs : Summable fun k => ‖A (b k)‖ ^ 2) :
    ∑ i, ‖A.adjoint (u i)‖ ^ 2 ≤ ∑' k, ‖A (b k)‖ ^ 2 := by
  have hp (i : ι) : HasSum (fun k => ‖⟪u i,A (b k)⟫_ℝ‖ ^ 2) (‖A.adjoint (u i)‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner (A.adjoint (u i)) (A.adjoint (u i))
    rw [real_inner_self_eq_norm_sq] at h
    apply h.congr_fun
    intro k
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (A (b k)) (u i), ← pow_two, Real.norm_eq_abs, sq_abs]
  calc
    _ = ∑ i, ∑' k, ‖⟪u i,A (b k)⟫_ℝ‖ ^ 2 := by simp only [(hp _).tsum_eq]
    _ = ∑' k, ∑ i, ‖⟪u i,A (b k)⟫_ℝ‖ ^ 2 :=
      (Summable.tsum_finsetSum (fun i _ => (hp i).summable)).symm
    _ ≤ _ := by
      have hsum : Summable fun k => ∑ i, ‖⟪u i,A (b k)⟫_ℝ‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (fun k => hu.sum_inner_products_le (A (b k))) hs
      exact hsum.tsum_le_tsum (fun k => hu.sum_inner_products_le (A (b k))) hs

/-- Apply the real Green-pairing transpose and the bounded (C_d)
weight on the projected space. Here (A=P_U C_d|_{iM}),
`q` is the projection into (iM), and `C` is (C_d|_{iM}).
The column norm of (A) is measured over a full real Hilbert basis. -/
theorem faceCubicGreen_rows (A : V →L[ℝ] E) (C : V →L[ℝ] W) (b : HilbertBasis κ ℝ V)
    (u : ι → E) (hu : Orthonormal ℝ u) (w : ι → ℝ) (q : ι → V) {ε : ℝ}
    (hTranspose : ∀ i v, ⟪u i,A v⟫_ℝ = (1 + (Real.sqrt (w i))⁻¹) * ⟪q i,v⟫_ℝ)
    (hs : Summable fun k => ‖A (b k)‖ ^ 2) (hSmall : (∑' k, ‖A (b k)‖ ^ 2) ≤ ε ^ 2) :
    ∑ i, (1 + (Real.sqrt (w i))⁻¹) ^ 2 * ‖C (q i)‖ ^ 2 ≤ (‖C‖ * ε) ^ 2 := by
  have hAdj (i : ι) : A.adjoint (u i) = (1 + (Real.sqrt (w i))⁻¹) • q i := by
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (u i) (A v), hTranspose,
      real_inner_smul_right, real_inner_comm (q i)]
  calc
    _ = ∑ i, ‖C (A.adjoint (u i))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hAdj, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ ∑ i, ‖C‖ ^ 2 * ‖A.adjoint (u i)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_pow]
      exact mul_le_mul_of_nonneg_left ((faceAdjointRows_sq_le A b u hu hs).trans hSmall) (sq_nonneg _)

end QG.Scalar.Laboratory
