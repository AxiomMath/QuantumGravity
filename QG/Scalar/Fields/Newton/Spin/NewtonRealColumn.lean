import QG.ScalarModel.WordArray
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Real residual estimates for self-adjoint columns and paired rows. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Taking the real part of the scalar target decreases the residual of a
self-adjoint column. -/
theorem newton_real_column {H : Hilbert} {T : Op H} {t : ℂ} {u : H.E}
    (hT : IsSelfAdjoint T) : ‖T u - t.re • u‖ ≤ ‖T u - t • u‖ := by
  have hSym : ⟪u, T u⟫_ℂ = ⟪T u, u⟫_ℂ := by
    rw [← T.adjoint_inner_right, hT.adjoint_eq]
  have hIm : (⟪T u, u⟫_ℂ).im = 0 := by
    have h := inner_im_symm (𝕜 := ℂ) (T u) u
    rw [hSym] at h
    change (⟪T u, u⟫_ℂ).im = -(⟪T u, u⟫_ℂ).im at h
    linarith
  have hCross : (⟪T u, t.re • u⟫_ℂ).re = (⟪T u, t • u⟫_ℂ).re := by
    rw [← Complex.coe_smul, inner_smul_right, inner_smul_right]
    simp [Complex.mul_re, hIm]
  have hScalar : ‖t.re • u‖ ≤ ‖t • u‖ := by
    rw [← Complex.coe_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (RCLike.abs_re_le_norm t) (norm_nonneg u)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, hCross]
  exact add_le_add (le_refl _) (pow_le_pow_left₀ (norm_nonneg _) hScalar 2)

/-- A self-adjoint sum of two columns inherits the sum of their complex
residual bounds at the real part of the combined scalar target. -/
theorem newton_paired_column {H : Hilbert} {T U : Op H} {t s : ℂ} {u : H.E} {δ ε : ℝ}
    (hPair : IsSelfAdjoint (T + U))
    (hT : ‖T u - t • u‖ ≤ δ) (hU : ‖U u - s • u‖ ≤ ε) :
    ‖(T + U) u - (t.re + s.re) • u‖ ≤ δ + ε := by
  calc
    _ ≤ ‖(T + U) u - (t + s) • u‖ := by
      simpa only [Complex.add_re] using newton_real_column (t := t + s) (u := u) hPair
    _ = ‖(T u - t • u) + (U u - s • u)‖ := by
      rw [add_apply, add_smul]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hT hU)

end QG.Scalar.Fields
