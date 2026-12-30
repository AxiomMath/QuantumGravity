import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialCap
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The original smooth clock taper has a uniformly integrable
delay kernel and fixed-order weighted delay tails. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic (packingTaper packingTaper_window scaledPackingTaper)
open scoped ContDiff FourierTransform SchwartzMap
open private Bplus_eq_fourier from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

namespace QG.Scalar.Evaporation.ClockTaperKernel

private theorem Bplus_scaled (f : Wave) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    Bplus (fun p => f (p/d)) t = d • Bplus f (d*t) := by
  let g (p : ℝ) := cis (d*t*p) * f p
  have hg : (fun p : ℝ => cis (t*p) * f (p/d)) = fun p => g (d⁻¹*p) := by
    funext p
    unfold g
    have h : d*t*(d⁻¹*p) = t*p := by field_simp [hd.ne']
    rw [h, div_eq_mul_inv, mul_comm p]
  rw [Bplus, hg, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hd, Bplus]
  rw [Complex.real_smul, Complex.real_smul]
  exact mul_div_assoc _ _ _

private theorem weighted_integrable {f : Wave} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (fun t => |t| ^ n * ‖Bplus f t‖) := by
  let F : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hf
  let B : 𝓢(ℝ, ℂ) := 𝓕 F
  let a := -(2 * Real.pi)⁻¹
  have hA : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hF := ((B.integrable_pow_mul volume n).comp_smul hA).const_mul
    (|a|⁻¹ ^ n * (Real.sqrt (2 * Real.pi))⁻¹)
  refine hF.congr (ae_of_all _ fun t => ?_)
  change (|a|⁻¹ ^ n * (Real.sqrt (2 * Real.pi))⁻¹) *
      (|a*t| ^ n * ‖B (a*t)‖) = _
  simp only [Bplus_eq_fourier]
  have ht : a*t = -t / (2 * Real.pi) := by unfold a; ring
  rw [← ht, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change |a|⁻¹ ^ n * (Real.sqrt (2 * Real.pi))⁻¹ *
      (|a*t| ^ n * ‖𝓕 f (a*t)‖) = _
  rw [abs_mul, mul_pow, div_eq_mul_inv]
  have ha : |a|⁻¹ ^ n * |a| ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr hA), one_pow]
  calc
    _ = (|a|⁻¹ ^ n * |a| ^ n) *
        (|t| ^ n * (‖𝓕 f (a*t)‖ * (Real.sqrt (2 * Real.pi))⁻¹)) := by ring
    _ = _ := by rw [ha, one_mul]

private theorem scaled_weight_integrable {f : Wave} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    Integrable (fun t => |t| ^ n * ‖Bplus (fun p => f (p/d)) t‖) := by
  have hF := ((weighted_integrable hf hc n).comp_smul hd.ne').const_mul (d⁻¹ ^ n * d)
  refine hF.congr (ae_of_all _ fun t => ?_)
  change (d⁻¹ ^ n * d) * (|d*t| ^ n * ‖Bplus f (d*t)‖) =
    |t| ^ n * ‖Bplus (fun p => f (p/d)) t‖
  rw [Bplus_scaled f hd, norm_smul, Real.norm_of_nonneg hd.le, abs_mul, abs_of_pos hd, mul_pow]
  have hD : d⁻¹ ^ n * d ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
  calc
    _ = (d⁻¹ ^ n * d ^ n) * (|t| ^ n * (d * ‖Bplus f (d*t)‖)) := by ring
    _ = _ := by rw [hD, one_mul]

/-- Dilation preserves the absolute kernel mass and prices the
delay moment by the inverse frequency width to its order. -/
theorem scaled_weight_eq (f : Wave) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ t, |t| ^ n * ‖Bplus (fun p => f (p/d)) t‖) =
      d⁻¹ ^ n * ∫ t, |t| ^ n * ‖Bplus f t‖ := by
  let g (t : ℝ) := |t| ^ n * ‖Bplus f t‖
  have h (t : ℝ) : |t| ^ n * ‖Bplus (fun p => f (p/d)) t‖ = (d⁻¹ ^ n * d) * g (d*t) := by
    rw [Bplus_scaled f hd, norm_smul, Real.norm_of_nonneg hd.le]
    unfold g
    rw [abs_mul, abs_of_pos hd, mul_pow]
    have hD : d⁻¹ ^ n * d ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
    calc
      _ = 1 * (|t| ^ n * (d * ‖Bplus f (d*t)‖)) := by rw [one_mul]
      _ = (d⁻¹ ^ n * d ^ n) * (|t| ^ n * (d * ‖Bplus f (d*t)‖)) := by rw [hD]
      _ = _ := by ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hd), smul_eq_mul, ← mul_assoc, mul_assoc (d⁻¹ ^ n),
    mul_inv_cancel₀ hd.ne', mul_one]

/-- The physical packing taper has a finite delay moment of every
fixed order, with the original reserve setting in the exact price. -/
theorem packing_kernel_moment {s : IdleLaw.Setting} (hs : 0 < reserve s) (n : ℕ) :
    Integrable (fun t => |t| ^ n * ‖Bplus (fun p => (scaledPackingTaper s p : ℂ)) t‖) ∧
      (∫ t, |t| ^ n * ‖Bplus (fun p => (scaledPackingTaper s p : ℂ)) t‖) =
        (reserve s)⁻¹ ^ n * ∫ t, |t| ^ n * ‖Bplus (fun p => (packingTaper p : ℂ)) t‖ := by
  let f : Wave := fun p => (packingTaper p : ℂ)
  have hf : ContDiff ℝ ∞ f := contDiff_infty.2
    (fun n => Complex.ofRealCLM.contDiff.comp (packingTaper_window.1 n))
  have he : tsupport f = tsupport packingTaper := by
    unfold tsupport
    congr 1
    ext p
    simp [f, Function.mem_support]
  have hc : HasCompactSupport f := by
    rw [HasCompactSupport, he]
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) packingTaper_window.2.2.2
  exact ⟨scaled_weight_integrable hf hc hs n, scaled_weight_eq f hs n⟩

/-- The absolute convolution cost of the discarded delays on the
literal taper at every fixed order. The weight uses the inverse
frequency-width and inverse flight-margin powers. -/
theorem packing_kernel_tail {s : IdleLaw.Setting} (hs : 0 < reserve s)
    {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ t in {t : ℝ | d < |t|}, ‖Bplus (fun p => (scaledPackingTaper s p : ℂ)) t‖) ≤
      (d * reserve s)⁻¹ ^ n * ∫ t, |t| ^ n * ‖Bplus (fun p => (packingTaper p : ℂ)) t‖ := by
  let w (t : ℝ) := ‖Bplus (fun p => (scaledPackingTaper s p : ℂ)) t‖
  let S := {t : ℝ | d < |t|}
  have h0 : Integrable w volume := by
    simpa only [pow_zero, one_mul] using (packing_kernel_moment hs 0).1
  have hn := (packing_kernel_moment hs n).1
  have hm : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  calc
    _ ≤ ∫ t in S, d⁻¹ ^ n * (|t| ^ n * w t) := by
      apply integral_mono_ae h0.restrict (hn.const_mul _).restrict
      filter_upwards [ae_restrict_mem hm] with t ht
      have hP : d ^ n ≤ |t| ^ n := pow_le_pow_left₀ hd.le ht.le n
      calc
        _ = d⁻¹ ^ n * (d ^ n * w t) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) (pow_nonneg (inv_nonneg.mpr hd.le) _)
    _ ≤ ∫ t, d⁻¹ ^ n * (|t| ^ n * w t) :=
      setIntegral_le_integral (hn.const_mul _) (ae_of_all _ fun _ => by positivity)
    _ = _ := by
      rw [integral_const_mul, (packing_kernel_moment hs n).2, ← mul_assoc, ← mul_pow, mul_inv]

end QG.Scalar.Evaporation.ClockTaperKernel
