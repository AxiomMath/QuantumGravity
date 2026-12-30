import QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator

/-! Rescaling the difference of two radial Green readings to the unit interval. -/

noncomputable section
open MeasureTheory Set
open scoped unitInterval

namespace QG.Scalar.Geometry.Optical

open QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open private rimNewtonIntegral_support from QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator

set_option autoImplicit false

/-- The radial Newton operator with its constant central value subtracted. -/
def equatorShell : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  let N := rimNewtonOperator zero_le_one
  N - (ContinuousLinearMap.const ℝ (M := ℝ) unitInterval).comp
    ((ContinuousMap.evalCLM ℝ (M := ℝ) 0).comp N)

private theorem equatorShell_apply (g : C(unitInterval, ℝ)) (t : unitInterval) :
    equatorShell g t = rimNewtonOperator zero_le_one g t - rimNewtonOperator zero_le_one g 0 := rfl

private theorem shellKernel_scale {r : ℝ} (hr : 0 < r) (t s : ℝ) :
    rimShellKernel (r*t) (r*s) = r * rimShellKernel t s := by
  unfold rimShellKernel
  rw [abs_mul r t, abs_mul r s, abs_of_pos hr, ← mul_max_of_nonneg _ _ hr.le,
    show (r*s)^2 = r*(r*s^2) by ring, mul_div_mul_left _ _ hr.ne', mul_div_assoc]

private theorem shellIntegral_scale {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f)
    (t : unitInterval) :
    (∫ s in 0..r, rimShellKernel (r*t) s * f s) =
    r^2 * rimNewtonOperator zero_le_one
      (⟨fun s : unitInterval => f (r*s), hf.comp (continuous_const.mul continuous_subtype_val)⟩) t := by
  have hScale :
      (∫ s in 0..r, rimShellKernel (r*t) s * f s) =
      r • ∫ s in (0:ℝ)..1, rimShellKernel (r*t) (r*s) * f (r*s) := by
    simpa only [mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (fun s => rimShellKernel (r*t) s * f s)
        (a := 0) (b := 1) r).symm
  rw [hScale]
  simp_rw [shellKernel_scale hr, mul_assoc, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    ← pow_two]
  congr 1
  rw [rimNewtonOperator_apply, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
    rw [projIcc_of_mem zero_le_one (⟨hs.1.le,hs.2⟩ : s ∈ Icc (0:ℝ) 1)]
    rfl

/-- On a nonnegative radius the difference from the center sees only inner shells.
The resulting linear operator on the rescaled density is independent of the radius. -/
theorem equatorShell_rescale {u f : ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    (hSupport : ∀ s > R, f s = 0)
    (hShell : ∀ r ≥ 0, u r = 1 + ∫ s in Ioi (0 : ℝ), rimShellKernel r s * f s)
    {r : ℝ} (hr : 0 ≤ r) (t : unitInterval) :
    u (r*t) - u 0 = r^2 * equatorShell
      (⟨fun s : unitInterval => f (r*s), hf.comp (continuous_const.mul continuous_subtype_val)⟩) t := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp
  let L := max R r
  have hL : r ≤ L := le_max_right _ _
  have hOuter (s : ℝ) (hs : s ∈ uIcc r L) : rimShellKernel (r*t) s = rimShellKernel 0 s := by
    rw [uIcc_of_le hL] at hs
    have hrt : r * (t:ℝ) ≤ r := mul_le_of_le_one_right hr.le t.2.2
    rw [rimShellKernel, rimShellKernel, abs_of_nonneg (mul_nonneg hr.le t.2.1),
      abs_of_nonneg (hr.le.trans hs.1), abs_zero, max_eq_right (hrt.trans hs.1),
      max_eq_right (hr.le.trans hs.1)]
  have hC (q : ℝ) : Continuous (fun s => rimShellKernel q s * f s) :=
    (rimShellKernel_continuous.comp (continuous_const.prodMk continuous_id)).mul hf
  have hTruncate (q : ℝ) :
      (∫ s in Ioi (0:ℝ), rimShellKernel q s * f s) = ∫ s in 0..L, rimShellKernel q s * f s := by
    rw [← rimNewtonIntegral_support f (fun s hs => hSupport s ((le_max_left _ _).trans_lt hs)) q,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hr.le.trans hL)]
  have hTail :
      (∫ s in r..L, rimShellKernel (r*t) s * f s) = ∫ s in r..L, rimShellKernel 0 s * f s :=
    intervalIntegral.integral_congr (fun s hs => by rw [hOuter s hs])
  rw [hShell _ (mul_nonneg hr.le t.2.1), hShell 0 le_rfl, hTruncate, hTruncate,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hC (r*t)).intervalIntegrable 0 r) ((hC (r*t)).intervalIntegrable r L),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hC 0).intervalIntegrable 0 r) ((hC 0).intervalIntegrable r L), hTail]
  have h0 := shellIntegral_scale hr hf (0 : unitInterval)
  change (∫ s in 0..r, rimShellKernel (r*0) s * f s) = _ at h0
  rw [mul_zero] at h0
  rw [shellIntegral_scale hr hf t, h0]
  rw [equatorShell_apply]
  ring

end QG.Scalar.Geometry.Optical
