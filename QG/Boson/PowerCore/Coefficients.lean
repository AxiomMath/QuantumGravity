import QG.Boson.Coherent

noncomputable section
open scoped NNReal ENNReal
namespace QG.Boson

private theorem real_power_coeff_zero {a : ℕ → ℝ}
    (h : ∀ t : ℝ, HasSum (fun n => a n * t ^ n) 0) (n : ℕ) : a n = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hs : Summable a := by simpa using (h 1).summable
  have hr : 1 ≤ p.radius := by
    have hnorm : Summable (fun j => ‖p j‖ * ((1 : ℝ≥0) : ℝ) ^ j) := by
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using hs.norm
    simpa using p.le_radius_of_summable hnorm
  have hp : HasFPowerSeriesAt 0 p 0 := by
    refine ⟨1, hr, by norm_num, ?_⟩
    intro t _
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply]
      using h t
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    using hp.apply_eq_zero n 1

/-- Real arguments suffice to determine the coefficients of a complex power series. -/
theorem power_coeff_zero_real {a : ℕ → ℂ}
    (h : ∀ t : ℝ, HasSum (fun n => a n * (t : ℂ) ^ n) 0) (n : ℕ) : a n = 0 := by
  apply Complex.ext
  · exact real_power_coeff_zero (fun t => by
      simpa only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] using Complex.hasSum_re (h t)) n
  · exact real_power_coeff_zero (fun t => by
      simpa only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, Complex.zero_im] using Complex.hasSum_im (h t)) n

end QG.Boson
