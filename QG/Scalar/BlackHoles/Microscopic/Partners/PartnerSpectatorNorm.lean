import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Lift a finite scalar matrix to Hilbert-valued spectator columns with the
same Euclidean operator-norm bound. -/

noncomputable section

open WithLp
open scoped Classical Matrix BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem scalarMatrix_sum_sq_norm_le (A : Matrix κ ι ℂ) (z : ι → ℂ) :
    (∑ i, ‖(A *ᵥ z) i‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, ‖z j‖ ^ 2 := by
  have h := A.l2_opNorm_mulVec (toLp 2 z)
  change ‖toLp 2 (A *ᵥ z)‖ ≤ ‖A‖ * ‖toLp 2 z‖ at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [mul_pow, EuclideanSpace.norm_sq_eq] using hsq

/-- A rectangular scalar matrix acting on a finite family of complex
inner-product-space vectors has the scalar Euclidean operator-norm bound.
The squared norms are summed over the entire output and input families. -/
theorem partnerSpectator_sum_sq_norm_le (A : Matrix κ ι ℂ) (v : ι → E) :
    (∑ i, ‖∑ j, A i j • v j‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  let S := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite _ (Set.finite_range v)
  let b := stdOrthonormalBasis ℂ S
  let u (j : ι) : S := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  let w (i : κ) : S := ∑ j, A i j • u j
  let z (k : Fin (Module.finrank ℂ S)) (j : ι) : ℂ := ⟪b k, u j⟫_ℂ
  have hinput (j : ι) : ‖v j‖ ^ 2 = ∑ k, ‖z k j‖ ^ 2 :=
    (b.sum_sq_norm_inner_right (u j)).symm
  have houtput (i : κ) : ‖∑ j, A i j • v j‖ ^ 2 = ∑ k, ‖(A *ᵥ z k) i‖ ^ 2 := by
    have hcoe : (w i : E) = ∑ j, A i j • v j := by simp [w, u]
    rw [← hcoe]
    change ‖w i‖ ^ 2 = _
    rw [← b.sum_sq_norm_inner_right]
    simp [w, z, inner_sum, inner_smul_right, Matrix.mulVec, dotProduct]
  calc
    _ = ∑ k, ∑ i, ‖(A *ᵥ z k) i‖ ^ 2 := by
      simp only [houtput]
      exact Finset.sum_comm
    _ ≤ ∑ k, ‖A‖ ^ 2 * ∑ j, ‖z k j‖ ^ 2 :=
      Finset.sum_le_sum fun k _ => scalarMatrix_sum_sq_norm_le A (z k)
    _ = ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
      simp only [← Finset.mul_sum, hinput]
      rw [Finset.sum_comm]

/-- Use any certified scalar upper bound as the spectator norm constant. -/
theorem partnerSpectator_sum_sq_norm_le_of_le (A : Matrix κ ι ℂ) (v : ι → E) {R : ℝ}
    (hA : ‖A‖ ≤ R) :
    (∑ i, ‖∑ j, A i j • v j‖ ^ 2) ≤ R ^ 2 * ∑ j, ‖v j‖ ^ 2 :=
  (partnerSpectator_sum_sq_norm_le A v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA 2)
      (Finset.sum_nonneg fun j _ => sq_nonneg ‖v j‖))

end QG.Scalar.Microscopic
