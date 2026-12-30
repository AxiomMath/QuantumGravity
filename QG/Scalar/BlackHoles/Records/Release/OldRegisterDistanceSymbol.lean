import QG.Scalar.BlackHoles.Records.Release.OldRegisterDistanceTraceReal

/-! The multiplier of the compact radial filter. The truncation is
normalized before the pullback, so the missing mass is positive. -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform ComplexConjugate

namespace QG.Scalar.Records.OldRegister

/-- The full and truncated filters use Mathlib's cycles per unit coordinate. -/
def distanceIdeal (R ξ : ℝ) : ℂ :=
  1 - (distanceCutoff (2 * Real.pi * ξ / distanceScale R) : ℂ)

def distanceSymbol (R ξ : ℝ) : ℂ :=
  (1 - 𝓕 (distanceKernelTruncated R) ξ) / (1 + (distanceKernelError R : ℂ))

variable {R : ℝ} (hR : 0 < R)

theorem distanceIdeal_norm (R ξ : ℝ) : ‖distanceIdeal R ξ‖ ≤ 1 := by
  rw [distanceIdeal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (distanceCutoff_le_one _))]
  exact sub_le_self _ (distanceCutoff_nonneg _)

private theorem normalization_norm (R : ℝ) :
    ‖1 + (distanceKernelError R : ℂ)‖ = 1 + distanceKernelError R := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg zero_le_one (distanceKernelError_nonneg R))]

include hR

theorem distanceSymbol_continuous : Continuous (distanceSymbol R) := by
  have h : Continuous (𝓕 (distanceKernelTruncated R)) := by
    rw [← Real.fourierTransform_toLp
      (memLp_one_iff_integrable.mpr (distanceKernelTruncated_integrable hR))]
    exact BoundedContinuousFunction.continuous _
  exact (continuous_const.sub h).div_const _

theorem distanceSymbol_real (ξ : ℝ) : conj (distanceSymbol R ξ) = distanceSymbol R ξ := by
  simp only [distanceSymbol, map_div₀, map_sub, map_add, map_one, Complex.conj_ofReal,
    distanceKernelTruncated_fourier_real hR]

private theorem truncation_le (ξ : ℝ) :
    ‖(1 - 𝓕 (distanceKernelTruncated R) ξ) - distanceIdeal R ξ‖ ≤ distanceKernelError R := by
  rw [distanceIdeal, ← distanceKernel_fourier hR, sub_sub_sub_cancel_left,
    Real.fourier_eq, Real.fourier_eq, ← integral_sub
      ((Real.fourierIntegral_convergent_iff ξ).mpr (distanceKernel_integrable hR))
      ((Real.fourierIntegral_convergent_iff ξ).mpr (distanceKernelTruncated_integrable hR))]
  apply (norm_integral_le_integral_norm _).trans
  simp only [← smul_sub, Circle.norm_smul, distanceKernelError, le_refl]

theorem distanceSymbol_norm (ξ : ℝ) : ‖distanceSymbol R ξ‖ ≤ 1 := by
  have h := distanceKernelError_nonneg R
  rw [distanceSymbol, norm_div, normalization_norm, div_le_one (by positivity)]
  exact (norm_le_norm_sub_add _ (distanceIdeal R ξ)).trans
    ((add_le_add (truncation_le hR ξ) (distanceIdeal_norm R ξ)).trans_eq (add_comm _ _))

theorem distanceSymbol_error (ξ : ℝ) :
    ‖distanceSymbol R ξ - distanceIdeal R ξ‖ ≤ 2 * distanceKernelError R := by
  have h := distanceKernelError_nonneg R
  have hn : (1 + (distanceKernelError R : ℂ)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [normalization_norm]; positivity)
  have he : distanceSymbol R ξ - distanceIdeal R ξ =
      ((1 - 𝓕 (distanceKernelTruncated R) ξ) - distanceIdeal R ξ -
        (distanceKernelError R : ℂ) * distanceIdeal R ξ) / (1 + (distanceKernelError R : ℂ)) := by
    rw [distanceSymbol, div_sub' hn]
    ring
  rw [he, norm_div, normalization_norm]
  refine (div_le_self (norm_nonneg _) (le_add_of_nonneg_right h)).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h]
  exact add_le_add (truncation_le hR ξ) (mul_le_of_le_one_right h (distanceIdeal_norm R ξ))

/-- Outside the distance test pay only the missing kernel tail. -/
theorem distanceSymbol_defect {ξ : ℝ} (hξ : distanceScale R / Real.pi ≤ |ξ|) :
    1 - ‖distanceSymbol R ξ‖^2 ≤ 4 * distanceKernelError R := by
  have hD := distanceScale_pos hR
  have ha : 2 ≤ |2 * Real.pi * ξ / distanceScale R| := by
    rw [abs_div, abs_of_pos hD, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      le_div_iff₀ hD]
    linarith only [(div_le_iff₀ Real.pi_pos).mp hξ]
  have hid : distanceIdeal R ξ = 1 := by simp [distanceIdeal, distanceCutoff_eq_zero ha]
  have h := norm_le_norm_sub_add (distanceIdeal R ξ) (distanceSymbol R ξ)
  rw [norm_sub_rev, hid, norm_one] at h
  have he := distanceSymbol_error hR ξ
  rw [hid] at he
  nlinarith only [h, he, sq_nonneg (1 - ‖distanceSymbol R ξ‖)]

end QG.Scalar.Records.OldRegister
