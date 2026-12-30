import QG.ScalarModel.Radiation
import QG.ScalarModel.Processes

/-! The small-count error rate for the off-vacuum expansion. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel

variable {L b u : ℕ → ℝ}

/-- The expansion remainder is eventually bounded by any positive multiple of
    the sum of the two leading amplitudes. -/
theorem rare_error_rate (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop (𝓝 0)) (hu : subpower atTop L u 0)
    (C : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, C * (countScale L b n) ^ 2 +
      u n * (|b n| / L n + b n ^ 2 + |b n| * countScale L b n) ≤
        δ * (|b n| + |countScale L b n|) := by
  have hinv : Tendsto (fun n => (Real.sqrt (L n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hsmall.1)
  have hroot : Tendsto (fun n => Real.sqrt (countScale L b n)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hs
  have hfirst : ∀ᶠ n in atTop, (Real.sqrt (L n))⁻¹ + Real.sqrt (countScale L b n) < δ :=
    (tendsto_order.mp (by simpa only [add_zero] using hinv.add hroot)).2 δ hδ
  have hsecond : ∀ᶠ n in atTop, C * countScale L b n + Real.sqrt (countScale L b n) < δ :=
    (tendsto_order.mp (by simpa only [mul_zero, add_zero] using (hs.const_mul C).add hroot)).2 δ hδ
  filter_upwards [hsmall.1.eventually_gt_atTop 0, hu (1 / 2) (by norm_num), hfirst, hsecond]
    with n hLn hun h₁ h₂
  have hu_le : u n ≤ Real.sqrt (L n) := (le_abs_self _).trans (by
    simpa only [zero_add, Real.sqrt_eq_rpow] using hun)
  have hcount : 0 ≤ countScale L b n := mul_nonneg hLn.le (sq_nonneg _)
  have hdiv : u n / L n ≤ (Real.sqrt (L n))⁻¹ := by
    rw [← Real.sqrt_div_self]
    exact div_le_div_of_nonneg_right hu_le hLn.le
  have hmul : u n * |b n| ≤ Real.sqrt (countScale L b n) := by
    rw [countScale, Real.sqrt_mul hLn.le, Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_right hu_le (abs_nonneg _)
  have hsq : |b n| * |b n| = b n ^ 2 := by rw [abs_mul_abs_self, pow_two]
  calc
    _ = (u n / L n + u n * |b n|) * |b n| +
          (C * countScale L b n + u n * |b n|) * countScale L b n := by
      rw [← hsq]
      ring
    _ ≤ δ * |b n| + δ * countScale L b n :=
      add_le_add
        (mul_le_mul_of_nonneg_right ((add_le_add hdiv hmul).trans h₁.le) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ((add_le_add le_rfl hmul).trans h₂.le) hcount)
    _ = _ := by rw [abs_of_nonneg hcount, mul_add]

/-- Errors with vanishing coefficients on either leading amplitude obey the same bound. -/
theorem rare_error_rate_with_errors (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop (𝓝 0)) (hu : subpower atTop L u 0)
    {t w : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (C : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, C * (countScale L b n) ^ 2 +
      u n * (|b n| / L n + b n ^ 2 + |b n| * countScale L b n) +
      t n * |b n| + w n * |countScale L b n| ≤ δ * (|b n| + |countScale L b n|) := by
  have hhalf : 0 < δ / 2 := half_pos hδ
  filter_upwards [rare_error_rate hsmall hs hu C (δ / 2) hhalf,
    (tendsto_order.mp ht).2 _ hhalf, (tendsto_order.mp hw).2 _ hhalf] with n h hnT hnW
  calc
    _ ≤ (δ / 2) * (|b n| + |countScale L b n|) +
        (δ / 2) * |b n| + (δ / 2) * |countScale L b n| :=
      add_le_add (add_le_add h (mul_le_mul_of_nonneg_right hnT.le (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right hnW.le (abs_nonneg _))
    _ = _ := by ring

end QG.Scalar.Fields
