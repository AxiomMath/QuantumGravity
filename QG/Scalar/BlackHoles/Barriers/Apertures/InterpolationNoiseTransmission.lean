import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering

/-! Relative error under the inverse squared modulus used in transmission. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH

namespace QG.Scalar.Barriers

private theorem norm_relative_lower {A P : ℂ} {ε : ℝ} (h : ‖P - A‖ ≤ ε * ‖A‖) :
    (1 - ε) * ‖A‖ ≤ ‖P‖ := by
  have hlo : ‖A‖ ≤ ‖P - A‖ + ‖P‖ := by
    simpa only [dist_eq_norm, sub_zero, norm_sub_rev A P] using dist_triangle A P (0 : ℂ)
  linarith

/-- A relative amplitude error produces a multiplicative error of at most 3ε
when taking the inverse squared modulus. -/
theorem inverse_norm_sq_relative_bounds {A P : ℂ} (hA : A ≠ 0) (hP : P ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (h : ‖P - A‖ ≤ ε * ‖A‖) :
    (1 - 3 * ε) / ‖P‖ ^ 2 ≤ 1 / ‖A‖ ^ 2 ∧
      1 / ‖A‖ ^ 2 ≤ (1 + 3 * ε) / ‖P‖ ^ 2 := by
  have hApos := norm_pos_iff.mpr hA
  have hPpos := norm_pos_iff.mpr hP
  have hAsq : 0 < ‖A‖ ^ 2 := pow_pos hApos 2
  have hPsq : 0 < ‖P‖ ^ 2 := pow_pos hPpos 2
  have hhi : ‖P‖ ≤ ‖P - A‖ + ‖A‖ := by
    simpa only [dist_eq_norm, sub_zero] using dist_triangle P A (0 : ℂ)
  have hupper : ‖P‖ ≤ (1 + ε) * ‖A‖ := by linarith
  constructor
  · apply (div_le_div_iff₀ hPsq hAsq).mpr
    rw [one_mul]
    calc
      _ ≤ ((1 - ε) * ‖A‖) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) hAsq.le
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hε₁) hApos.le) (norm_relative_lower h) 2
  · apply (div_le_div_iff₀ hAsq hPsq).mpr
    rw [one_mul]
    calc
      _ ≤ ((1 + ε) * ‖A‖) ^ 2 := pow_le_pow_left₀ hPpos.le hupper 2
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hε (sub_nonneg.mpr hε₁)]) hAsq.le

/-- For a strictly subunit relative error the interpolated amplitude is nonzero
and its modulus bounds the transmission on both sides. -/
theorem transmission_relative_bounds (F : Barrier) (i : ModeIndex) {z ε : ℝ} {P : ℂ}
    (hz : 0 < z) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (h : ‖P - F.A i.type i.degree z‖ ≤ ε * ‖F.A i.type i.degree z‖) :
    (1 - 3 * ε) / ‖P‖ ^ 2 ≤ Γ F i.type i.degree z ∧
      Γ F i.type i.degree z ≤ (1 + 3 * ε) / ‖P‖ ^ 2 := by
  have hA := A_ne_zero F i.high hz
  have hP : P ≠ 0 := norm_pos_iff.mp
    ((mul_pos (sub_pos.mpr hε₁) (norm_pos_iff.mpr hA)).trans_le (norm_relative_lower h))
  simpa only [Γ, norm_inv, inv_pow, one_div] using inverse_norm_sq_relative_bounds hA hP hε hε₁.le h

end QG.Scalar.Barriers
