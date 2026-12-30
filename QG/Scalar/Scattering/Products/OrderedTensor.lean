import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Completed complex tensor products for ordered incident factors. -/

noncomputable section

open UniformSpace
open scoped InnerProductSpace TensorProduct

namespace QG.Scalar.Scattering

variable {E F G K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The Hilbert space completion of the complex tensor product. -/
abbrev OrderedTensor (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  Completion (E ⊗[ℂ] F)

/-- An elementary tensor in the completed space. -/
def orderedPure (x : E) (y : F) : OrderedTensor E F := ↑(x ⊗ₜ[ℂ] y)

@[simp] theorem orderedPure_inner (x x' : E) (y y' : F) :
    ⟪orderedPure x y, orderedPure x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ := by
  rw [orderedPure, orderedPure, Completion.inner_coe, TensorProduct.inner_tmul]

@[simp] theorem orderedPure_norm (x : E) (y : F) :
    ‖orderedPure x y‖ = ‖x‖ * ‖y‖ := by
  rw [orderedPure, Completion.norm_coe, TensorProduct.norm_tmul]

/-- Extend the tensor product of two bounded maps to the completions. -/
def orderedTensorMap (A : E →L[ℂ] G) (B : F →L[ℂ] K) :
    OrderedTensor E F →L[ℂ] OrderedTensor G K :=
  (TensorProduct.mapL A B).completion

@[simp] theorem orderedTensorMap_pure (A : E →L[ℂ] G) (B : F →L[ℂ] K) (x : E) (y : F) :
    orderedTensorMap A B (orderedPure x y) = orderedPure (A x) (B y) := by
  simp only [orderedTensorMap, orderedPure, ContinuousLinearMap.completion_apply_coe,
    TensorProduct.mapL_tmul]

theorem orderedTensorMap_norm_le (A : E →L[ℂ] G) (B : F →L[ℂ] K) :
    ‖orderedTensorMap A B‖ ≤ ‖A‖ * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  refine Completion.induction_on z
    (isClosed_le (orderedTensorMap A B).continuous.norm (continuous_const.mul continuous_norm))
    fun u => ?_
  rw [orderedTensorMap, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe,
    Completion.norm_coe]
  exact (TensorProduct.mapL A B).le_of_opNorm_le (TensorProduct.norm_mapL_le A B) u

/-- Insert a fixed first factor into the completed tensor product. -/
def orderedInsert (x : E) : F →L[ℂ] OrderedTensor E F :=
  Completion.toComplL ∘L TensorProduct.mkL ℂ E F x

@[simp] theorem orderedInsert_apply (x : E) (y : F) :
    orderedInsert x y = orderedPure x y := rfl

@[simp] theorem orderedInsert_adjoint [CompleteSpace F] (x y : E) (v : F) :
    (orderedInsert x).adjoint (orderedPure y v) = ⟪x, y⟫_ℂ • v := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, orderedInsert_apply, orderedPure_inner,
    inner_smul_right]

/-- Pairings against elementary tensors determine a vector in the completion. -/
theorem orderedPure_ext {u v : OrderedTensor E F}
    (h : ∀ x y, ⟪orderedPure x y, u⟫_ℂ = ⟪orderedPure x y, v⟫_ℂ) : u = v := by
  apply ext_inner_left ℂ
  intro z
  refine Completion.induction_on z
    (isClosed_eq (Continuous.inner (𝕜 := ℂ) continuous_id (continuous_const (y := u)))
      (Continuous.inner (𝕜 := ℂ) continuous_id (continuous_const (y := v)))) fun a => ?_
  induction a using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add a b ha hb => rw [Completion.coe_add, inner_add_left, inner_add_left, ha, hb]

end QG.Scalar.Scattering
