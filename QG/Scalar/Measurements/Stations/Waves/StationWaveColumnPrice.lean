import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A joint bound for the two equatorial Fourier columns. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveColumnPrice {b M : ℝ}
    {X Y f : ℝ → ℂ} (hX : ContinuousOn X (Icc 0 b))
    (hY : ContinuousOn Y (Icc 0 b)) (hf : Continuous f)
    (hs : tsupport f ⊆ Ioo 0 b)
    (h : Real.sqrt (∫ r in Ioc (0:ℝ) b, ‖X r + Complex.I * Y r‖^2) ≤ M) :
    |(∫ r in Ioc (0:ℝ) b, X r * f r).re - (∫ r in Ioc (0:ℝ) b, Y r * f r).im| ≤
      M * Real.sqrt (∫ r : ℝ, ‖f r‖^2) := by
  let U (r : ℝ) := X r + Complex.I * Y r
  let μ := volume.restrict (Ioc (0:ℝ) b)
  have hU : ContinuousOn U (Icc 0 b) := hX.add (continuousOn_const.mul hY)
  have hLp (g : ℝ → ℂ) (hg : ContinuousOn g (Icc 0 b)) : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm
      ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc)).mpr
    exact (hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfLp := hLp f hf.continuousOn
  have hXf : Integrable (fun r => X r * f r) μ := (hLp X hX).integrable_mul hfLp
  have hYf : Integrable (fun r => Y r * f r) μ := (hLp Y hY).integrable_mul hfLp
  have hSplit : (∫ r, U r * f r ∂μ).re =
      (∫ r, X r * f r ∂μ).re - (∫ r, Y r * f r ∂μ).im := by
    simp only [U, add_mul, mul_assoc]
    rw [integral_add hXf (hYf.const_mul Complex.I), integral_const_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, sub_eq_add_neg]
  have hWhole : (∫ r, ‖f r‖^2 ∂μ) = ∫ r : ℝ, ‖f r‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    have hz : f r = 0 := image_eq_zero_of_notMem_tsupport
      (fun hr' => hr (Ioo_subset_Ioc_self (hs hr')))
    simp [hz]
  have hCS : (∫ r, ‖U r‖ * ‖f r‖ ∂μ) ≤
      Real.sqrt (∫ r, ‖U r‖^2 ∂μ) * Real.sqrt (∫ r, ‖f r‖^2 ∂μ) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using
      integral_mul_norm_le_Lp_mul_Lq (f := U) (g := f) Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using hLp U hU)
        (by simpa only [ENNReal.ofReal_ofNat] using hfLp)
  change |(∫ r, X r * f r ∂μ).re - (∫ r, Y r * f r ∂μ).im| ≤ _
  rw [← hSplit]
  calc
    _ ≤ ‖∫ r, U r * f r ∂μ‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ r, ‖U r‖ * ‖f r‖ ∂μ := by
      simpa only [norm_mul] using norm_integral_le_integral_norm (μ := μ) (fun r => U r * f r)
    _ ≤ _ := hCS
    _ ≤ _ := by
      rw [hWhole]
      exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

end QG.Scalar.Measurements.Stations
