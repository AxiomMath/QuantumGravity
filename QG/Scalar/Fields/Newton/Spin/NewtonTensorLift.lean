import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.Pi

/-! Finite column domination with an arbitrary inner-product spectator. -/

noncomputable section

open scoped TensorProduct

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- A bound for every scalar combination of finitely many active columns
also holds when the coefficients are arbitrary spectator vectors. -/
theorem newton_tensor_lift {E F G ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (x : ι → E) (y : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : ι → ℂ, ‖∑ i, a i • y i‖ ≤ C * ‖∑ i, a i • x i‖) (z : ι → G) :
    ‖∑ i, z i ⊗ₜ[ℂ] y i‖ ≤ C * ‖∑ i, z i ⊗ₜ[ℂ] x i‖ := by
  classical
  let X : (ι → ℂ) →ₗ[ℂ] E := LinearMap.lsum ℂ (fun _ : ι => ℂ) ℂ
    (fun i => LinearMap.toSpanSingleton ℂ E (x i))
  let Y : (ι → ℂ) →ₗ[ℂ] F := LinearMap.lsum ℂ (fun _ : ι => ℂ) ℂ
    (fun i => LinearMap.toSpanSingleton ℂ F (y i))
  have hComb (a : ι → ℂ) : ‖Y a‖ ≤ C * ‖X a‖ := by
    simpa [X, Y, LinearMap.sum_apply, LinearMap.toSpanSingleton] using h a
  have hKer : LinearMap.ker X ≤ LinearMap.ker Y := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    apply norm_le_zero_iff.mp
    simpa [ha] using hComb a
  let T₀ := ((LinearMap.ker X).liftQ Y hKer).comp X.quotKerEquivRange.symm.toLinearMap
  have hApply (a : ι → ℂ) : T₀ (X.rangeRestrict a) = Y a := by
    change (LinearMap.ker X).liftQ Y hKer
      (X.quotKerEquivRange.symm ⟨X a, LinearMap.mem_range_self X a⟩) = Y a
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hBound (v : LinearMap.range X) : ‖T₀ v‖ ≤ C * ‖v‖ := by
    obtain ⟨a, rfl⟩ := X.surjective_rangeRestrict v
    rw [hApply]
    exact hComb a
  let T := T₀.mkContinuous C hBound
  have hT : ‖T‖ ≤ C := T₀.mkContinuous_norm_le hC hBound
  let v (i : ι) : LinearMap.range X := X.rangeRestrict (Pi.single i 1)
  have hX (i : ι) : (v i : E) = x i := by
    change X (Pi.single i 1) = x i
    simp only [X, LinearMap.lsum_piSingle, LinearMap.toSpanSingleton_apply_one]
  have hY (i : ι) : T (v i) = y i := by
    change T₀ (X.rangeRestrict (Pi.single i 1)) = y i
    rw [hApply]
    simp only [Y, LinearMap.lsum_piSingle, LinearMap.toSpanSingleton_apply_one]
  let w : G ⊗[ℂ] LinearMap.range X := ∑ i, z i ⊗ₜ[ℂ] v i
  let J := (LinearMap.range X).subtypeₗᵢ.lTensor G
  have hInput : J w = ∑ i, z i ⊗ₜ[ℂ] x i := by
    simp [w, J, map_sum, LinearMap.lTensor_tmul, hX]
  have hOutput : T.lTensor G w = ∑ i, z i ⊗ₜ[ℂ] y i := by
    rw [show w = ∑ i, z i ⊗ₜ[ℂ] v i from rfl, map_sum]
    simp only [ContinuousLinearMap.lTensor_tmul, hY]
  rw [← hOutput, ← hInput, J.norm_map]
  exact ((T.lTensor G).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.norm_lTensor_le G T).trans hT) (norm_nonneg _))

end QG.Scalar.Fields
