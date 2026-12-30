import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The signed Taylor estimate on the strength segment. -/

open Set
open scoped Interval

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed first-order Taylor remainder is bounded by half the second
derivative bound times the square of the strength. -/
theorem closingList_rareOrientation_signedTaylor {V V₁ V₂ : ℝ → E} {b C : ℝ}
    (hV : ∀ t ∈ uIcc 0 b, HasDerivAt V (V₁ t) t)
    (hV₁ : ∀ t ∈ uIcc 0 b, HasDerivAt V₁ (V₂ t) t)
    (hV₂ : ∀ t ∈ uIcc 0 b, ‖V₂ t‖ ≤ C) :
    ‖V b - (V 0 + b • V₁ 0)‖ ≤ C * b ^ 2 / 2 := by
  have hLip (t : ℝ) (ht : t ∈ uIcc 0 b) : ‖V₁ t - V₁ 0‖ ≤ C * |t| := by
    simpa only [sub_zero, Real.norm_eq_abs] using
      (convex_uIcc (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (hV₁ z hz).hasDerivWithinAt) hV₂ left_mem_uIcc ht
  have hPath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : b * t ∈ uIcc 0 b := by
    rw [← segment_eq_uIcc]
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, ?_⟩
    simp [mul_comm]
  let R (t : ℝ) := V (b * t) - (V 0 + (b * t) • V₁ 0)
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt R (b • (V₁ (b * t) - V₁ 0)) t := by
    have ht' : HasDerivAt (fun x : ℝ => b * x) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have hCurve := (hV (b * t) (hPath t ht)).scomp t ht'
    have hLinear := (ht'.smul_const (V₁ 0)).const_add (V 0)
    change HasDerivAt ((fun x : ℝ => V (b * x)) - fun x : ℝ => V 0 + (b * x) • V₁ 0)
      (b • (V₁ (b * t) - V₁ 0)) t
    rw [smul_sub]
    exact hCurve.sub hLinear
  have hQuad (t : ℝ) :
      HasDerivAt (fun x : ℝ => (C * b ^ 2 / 2) * x ^ 2) (C * b ^ 2 * t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (C * b ^ 2 / 2)) using 1 <;>
      simp [id]
    ring
  have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖b • (V₁ (b * t) - V₁ 0)‖ ≤ C * b ^ 2 * t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    calc
      ‖b • (V₁ (b * t) - V₁ 0)‖ ≤ |b| * (C * |b * t|) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hLip _ (hPath t ht')) (abs_nonneg _)
      _ = C * b ^ 2 * t := by
        rw [abs_mul, abs_of_nonneg ht.1, ← sq_abs b]
        ring
  have hR₀ : ‖R 0‖ ≤ (C * b ^ 2 / 2) * (0 : ℝ) ^ 2 := by simp [R]
  have hTaylor := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hR t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hR t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hR₀ hQuad hBound
    (right_mem_Icc.mpr zero_le_one)
  simpa only [R, mul_one, one_pow] using hTaylor

end QG.Scalar.Dynamics.Radiation
