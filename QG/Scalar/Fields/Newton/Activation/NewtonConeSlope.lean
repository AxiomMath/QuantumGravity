import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

/-! A uniform slope bound for the cone factor of the soft multiplier. -/

noncomputable section

namespace QG.Scalar.Fields

open private softGamma from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

/-- The cone ramp has a slope bound linear in the reference coordinates,
with the dependence on the ramp width isolated in the inverse-width factor. -/
theorem newton_cone_slope {T : ℝ} (hT : 0 ≤ T)
    (hSlope : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ T * |s - t|) :
    ∃ K ≥ (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ∀ P p : Fin 7 → ℝ,
      let D := fun q : Fin 7 → ℝ => q 2 ^ 2 - (q 4 ^ 2 + q 5 ^ 2 + q 6 ^ 2)
      |softGamma (D P / ε) - softGamma (D p / ε)| ≤
        K * (1 + ε⁻¹) * (1 + ‖p‖) * ‖P - p‖ := by
  refine ⟨1 + 4 * T, by positivity, ?_⟩
  intro ε hε P p D
  have hInv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  have hInvOne : 1 ≤ 1 + ε⁻¹ := le_add_of_nonneg_right hInv
  by_cases hFar : 1 ≤ ‖P - p‖
  · have hRange (s : ℝ) : 0 ≤ softGamma s ∧ softGamma s ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hBound : |softGamma (D P / ε) - softGamma (D p / ε)| ≤ 1 := by
      obtain ⟨hP₀, hP₁⟩ := hRange (D P / ε)
      obtain ⟨hp₀, hp₁⟩ := hRange (D p / ε)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hCoefficient : 1 ≤ (1 + 4 * T) * (1 + ε⁻¹) * (1 + ‖p‖) := by
      calc
        1 = 1 * 1 * 1 := by norm_num
        _ ≤ _ := mul_le_mul
          (mul_le_mul (le_add_of_nonneg_right (by positivity)) hInvOne zero_le_one (by positivity))
          (le_add_of_nonneg_right (norm_nonneg _)) zero_le_one (by positivity)
    exact hBound.trans (by
      simpa only [one_mul] using mul_le_mul hCoefficient hFar zero_le_one (by positivity))
  · have hSmall := lt_of_not_ge hFar
    have hDelta (i : Fin 7) : |P i - p i| ≤ ‖P - p‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (P - p) i
    have hp (i : Fin 7) : |p i| ≤ ‖p‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i
    let E (i : Fin 7) : ℝ := P i ^ 2 - p i ^ 2
    have hSquare (i : Fin 7) : |E i| ≤ 2 * (1 + ‖p‖) * ‖P - p‖ := by
      have hSum : |P i + p i| ≤ 2 * (1 + ‖p‖) := by
        rw [show P i + p i = (P i - p i) + 2 * p i by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
        linarith only [hDelta i, hp i, hSmall]
      change |P i ^ 2 - p i ^ 2| ≤ _
      rw [sq_sub_sq, abs_mul]
      exact mul_le_mul hSum (hDelta i) (abs_nonneg _) (by positivity)
    have hExpand : D P - D p = E 2 - E 4 - E 5 - E 6 := by
      dsimp only [D, E]
      ring
    have hCone : |D P - D p| ≤ 8 * (1 + ‖p‖) * ‖P - p‖ := by
      rw [hExpand]
      linarith only [abs_sub (E 2) (E 4), abs_sub (E 2 - E 4) (E 5),
        abs_sub (E 2 - E 4 - E 5) (E 6), hSquare 2, hSquare 4, hSquare 5, hSquare 6]
    have hArg : D P / ε / 2 - 1 - (D p / ε / 2 - 1) = (D P - D p) * ε⁻¹ * (1 / 2) := by
      ring
    have hScaled : |softGamma (D P / ε) - softGamma (D p / ε)| ≤
        T * ε⁻¹ / 2 * |D P - D p| := calc
      _ ≤ T * |D P / ε / 2 - 1 - (D p / ε / 2 - 1)| := hSlope _ _
      _ = _ := by
        rw [hArg, abs_mul, abs_mul, abs_of_nonneg hInv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
    calc
      _ ≤ T * ε⁻¹ / 2 * |D P - D p| := hScaled
      _ ≤ T * ε⁻¹ / 2 * (8 * (1 + ‖p‖) * ‖P - p‖) := mul_le_mul_of_nonneg_left hCone (by positivity)
      _ = (4 * T * ε⁻¹) * (1 + ‖p‖) * ‖P - p‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
            hInv (by positivity)) (by positivity)) (norm_nonneg _)

end QG.Scalar.Fields
