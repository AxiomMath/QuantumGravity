import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace

/-! Matrix coefficients of an operator compressed to a finite-dimensional subspace. -/

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace QG.Scalar.Binding.PrivateSourceMatrix

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) [FiniteDimensional ℂ S]

local notation "D" => Module.finrank ℂ S

/-- The standard orthonormal coordinates of the retained subspace. -/
def axis : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] S :=
  (stdOrthonormalBasis ℂ S).repr.symm

private def compression (T : E →L[ℂ] E) : S →L[ℂ] S :=
  S.orthogonalProjectionOnto ∘L T ∘L S.subtypeL

/-- The matrix of the orthogonal compression in the retained coordinates. -/
def matrix (T : E →L[ℂ] E) : Matrix (Fin D) (Fin D) ℂ :=
  (compression S T).toLinearMap.toMatrix (stdOrthonormalBasis ℂ S).toBasis
    (stdOrthonormalBasis ℂ S).toBasis

/-- Positive operators have positive semidefinite compressions. -/
theorem matrix_posSemidef [CompleteSpace E] {T : E →L[ℂ] E} (hT : T.IsPositive) :
    (matrix S T).PosSemidef := by
  apply (LinearMap.posSemidef_toMatrix_iff (stdOrthonormalBasis ℂ S)).mpr
  have h := hT.adjoint_conj S.subtypeL
  rw [S.adjoint_subtypeL] at h
  exact h.toLinearMap

/-- Compression carries the complementary operator to the complementary matrix. -/
theorem matrix_one_sub (T : E →L[ℂ] E) : matrix S (1 - T) = 1 - matrix S T := by
  have h : compression S (1 - T) = 1 - compression S T := by
    ext1 u
    change S.orthogonalProjectionOnto ((u : E) - T (u : E)) =
      u - S.orthogonalProjectionOnto (T (u : E))
    rw [map_sub, S.orthogonalProjectionOnto_mem_subspace_eq_self]
  simp [matrix, h, ContinuousLinearMap.toLinearMap_sub]

/-- An upper bound by the identity passes to the compression. -/
theorem one_sub_matrix_posSemidef [CompleteSpace E] {T : E →L[ℂ] E} (hT : (1 - T).IsPositive) :
    (1 - matrix S T).PosSemidef := by
  rw [← matrix_one_sub S T]
  exact matrix_posSemidef S hT

private theorem axis_matrix_apply (T : E →L[ℂ] E) (v : EuclideanSpace ℂ (Fin D)) :
    axis S (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin D) (matrix S T) v) =
      compression S T (axis S v) := by
  let b := stdOrthonormalBasis ℂ S
  have hcoord (x : S) : (⇑(b.toBasis.repr x) : Fin D → ℂ) = (b.repr x).ofLp :=
    funext fun i => b.coe_toBasis_repr_apply x i
  apply b.repr.injective
  have hv : b.repr (axis S v) = v := b.repr.apply_symm_apply v
  change b.repr (b.repr.symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin D) (matrix S T) v)) =
    b.repr (compression S T (axis S v))
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM]
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (compression S T).toLinearMap
    (axis S v)
  change (matrix S T).mulVec (b.toBasis.repr (axis S v)) =
    ⇑(b.toBasis.repr (compression S T (axis S v))) at h
  simpa only [hcoord, hv] using h

/-- In retained coordinates the matrix form is the original operator form. -/
theorem matrix_quadraticForm (T : E →L[ℂ] E) (v : EuclideanSpace ℂ (Fin D)) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin D) (matrix S T) v⟫_ℂ =
      ⟪(axis S v : E), T (axis S v)⟫_ℂ := by
  rw [← (axis S).inner_map_map, axis_matrix_apply]
  exact S.inner_orthogonalProjectionOnto_eq_of_mem_left (axis S v) (T (axis S v))

/-- The matrix trace equals the linear-map trace of the orthogonal compression. -/
theorem matrix_trace (T : E →L[ℂ] E) :
    (matrix S T).trace =
      LinearMap.trace ℂ S (S.orthogonalProjectionOnto ∘L T ∘L S.subtypeL).toLinearMap :=
  (LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ S).toBasis
    (compression S T).toLinearMap).symm

end QG.Scalar.Binding.PrivateSourceMatrix
