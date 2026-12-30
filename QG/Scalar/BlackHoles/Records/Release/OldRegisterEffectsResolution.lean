import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-! Positive resolutions on the travelling band and the full one-leg output. -/

noncomputable section

open Module
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records.OldRegisterEffects

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A finite family of positive effects that sums to the identity. -/
structure PositiveResolution (B : ι → E →L[ℂ] E) : Prop where
  positive : ∀ i, (B i).IsPositive
  total : ∑ i, B i = 1

variable [CompleteSpace E] [CompleteSpace F]

/-- Pull the finite output partition back through the contraction.
The extra outcome pays the defect of the contraction. -/
def withResidual (U : E →L[ℂ] F) (φ : ι → F →L[ℂ] F) : Option ι → E →L[ℂ] E
  | none => 1 - U.adjoint ∘L U
  | some i => U.adjoint ∘L φ i ∘L U

/-- The defect and the compressed partition form a positive resolution on the input. -/
theorem withResidual_resolution (U : E →L[ℂ] F) (hU : ‖U‖ ≤ 1)
    (φ : ι → F →L[ℂ] F) (hφ : PositiveResolution φ) :
    PositiveResolution (withResidual U φ) := by
  constructor
  · intro i
    cases i with
    | none =>
      have hGram := ContinuousLinearMap.isPositive_adjoint_comp_self U
      have hNorm : ‖U.adjoint ∘L U‖ ≤ 1 := by
        rw [ContinuousLinearMap.norm_adjoint_comp_self]
        exact (mul_le_of_le_one_right (norm_nonneg _) hU).trans hU
      exact ContinuousLinearMap.le_def.mp
        ((CStarAlgebra.norm_le_one_iff_of_nonneg _
          (ContinuousLinearMap.nonneg_iff_isPositive.mpr hGram)).mp hNorm)
    | some i => exact (hφ.positive i).adjoint_conj U
  · have hSum : (∑ i, U.adjoint ∘L φ i ∘L U) = U.adjoint ∘L U := by
      ext x
      have he := DFunLike.congr_fun hφ.total (U x)
      simp only [sum_apply, one_apply_eq_self] at he
      simpa only [sum_apply, ContinuousLinearMap.comp_apply, map_sum]
        using congrArg U.adjoint he
    rw [Fintype.sum_option]
    change 1 - U.adjoint ∘L U + (∑ i, U.adjoint ∘L φ i ∘L U) = 1
    rw [hSum,sub_add_cancel]

end QG.Scalar.Records.OldRegisterEffects
