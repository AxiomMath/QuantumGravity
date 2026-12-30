import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Signed cancellation on the rescaled line at a quartic zero. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry

/-- The rescaled quartic-zero source on a line. The numerator's odd power
accounts for the third-order gradient and the second-order Laplacian. -/
def quarticSourceKernel (s A B : ℝ) : ℝ :=
  s^5 * B / (√(1 + A * s^4))^5

private theorem norm_quarticSourceKernel_le {c M A B : ℝ} (hc : 0 < c)
    (hcA : c ≤ A) (hM : ‖B‖ ≤ M) (s : ℝ) :
    ‖quarticSourceKernel s A B‖ ≤ 2 * M * max 1 ((√c)^5)⁻¹ / (1 + s^2) := by
  have hMn : 0 ≤ M := (norm_nonneg _).trans hM
  have hAn : 0 ≤ A := hc.le.trans hcA
  have hrad : 0 ≤ 1 + A * s^4 := by positivity
  have hroot : 0 < √(1 + A * s^4) := Real.sqrt_pos_of_pos (by positivity)
  have hsc : 0 < √c := Real.sqrt_pos_of_pos hc
  have hnorm : ‖s‖^2 = s^2 := by rw [Real.norm_eq_abs, sq_abs]
  have hbase : 1 ≤ √(1 + A * s^4) := by
    calc
      (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + A * s^4) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hlarge : √c * ‖s‖^2 ≤ √(1 + A * s^4) := by
    rw [← sq_le_sq₀ (by positivity : 0 ≤ √c * ‖s‖^2) hroot.le, mul_pow,
      Real.sq_sqrt hc.le, Real.sq_sqrt hrad, hnorm,
      show (s^2)^2 = s^4 by ring]
    linarith only [mul_le_mul_of_nonneg_right hcA (by positivity : 0 ≤ s^4)]
  rw [quarticSourceKernel, norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg hroot.le 5)]
  have hpos : 0 < 1 + s^2 := by positivity
  by_cases hs : ‖s‖ ≤ 1
  · have hn : ‖s‖^5 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg s) hs 5
    have hd : 1 ≤ (√(1 + A * s^4))^5 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hbase 5
    have hS : 1 + s^2 ≤ 2 := by
      rw [← hnorm]
      nlinarith only [hs, norm_nonneg s,
        mul_le_mul hs hs (norm_nonneg s) zero_le_one]
    refine (div_le_div₀ hMn ?_ zero_lt_one hd).trans ?_
    · nlinarith only [mul_le_mul hn hM (norm_nonneg B) zero_le_one]
    · rw [div_one, le_div_iff₀ hpos]
      calc
        M * (1 + s^2) ≤ 2 * M := by linarith only [mul_le_mul_of_nonneg_left hS hMn]
        _ ≤ 2 * M * max 1 ((√c)^5)⁻¹ := le_mul_of_one_le_right (by positivity) (le_max_left ..)
  · have hs' : 1 ≤ ‖s‖ := le_of_not_ge hs
    have hsp : 0 < ‖s‖ := zero_lt_one.trans_le hs'
    have hd : (√c)^5 * ‖s‖^10 ≤ (√(1 + A * s^4))^5 := by
      have hl := pow_le_pow_left₀ (by positivity : 0 ≤ √c * ‖s‖^2) hlarge 5
      convert hl using 1
      ring
    have hS : 1 + s^2 ≤ 2 * ‖s‖^5 := by
      rw [← hnorm]
      have hp₁ : 1 ≤ ‖s‖^2 := one_le_pow₀ hs'
      have hp₂ : ‖s‖^2 ≤ ‖s‖^5 := pow_le_pow_right₀ hs' (by decide)
      linarith only [hp₁, hp₂]
    have hden : 0 < (√c)^5 * ‖s‖^10 := by positivity
    refine (div_le_div₀ (mul_nonneg (by positivity) hMn)
      (mul_le_mul_of_nonneg_left hM (by positivity)) hden hd).trans ?_
    have hre : ‖s‖^5 * M / ((√c)^5 * ‖s‖^10) = (M * ((√c)^5)⁻¹) / ‖s‖^5 := by
      field_simp [hsc.ne', hsp.ne']
    rw [hre, div_le_div_iff₀ (by positivity : 0 < ‖s‖^5) hpos]
    calc
      M * ((√c)^5)⁻¹ * (1 + s^2) ≤ M * ((√c)^5)⁻¹ * (2 * ‖s‖^5) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 2 * M * ((√c)^5)⁻¹ * ‖s‖^5 := by ring
      _ ≤ 2 * M * max 1 ((√c)^5)⁻¹ * ‖s‖^5 := by
        gcongr
        exact le_max_right ..

/-- After the quartic spatial rescaling, a continuous limiting coefficient
leaves an integrable odd function, whose Lebesgue integral is zero.
The domination is uniform in the positive scale and uses only the two
stated coefficient bounds. -/
theorem tendsto_integral_quarticSourceKernel {A B : ℝ → ℝ}
    (hAm : Measurable A) (hBm : Measurable B) (hA₀ : ContinuousAt A 0)
    (hB₀ : ContinuousAt B 0) {c M : ℝ} (hc : 0 < c)
    (hA : ∀ t, c ≤ A t) (hB : ∀ t, ‖B t‖ ≤ M) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s : ℝ, quarticSourceKernel s (A (r n * s)) (B (r n * s)))
      atTop (𝓝 0) := by
  have hD (n : ℕ) : AEStronglyMeasurable
      (fun s : ℝ => quarticSourceKernel s (A (r n * s)) (B (r n * s))) volume := by
    unfold quarticSourceKernel
    exact (((measurable_id.pow_const 5).mul (hBm.comp (measurable_const.mul measurable_id))).div
      ((Real.continuous_sqrt.measurable.comp
        (measurable_const.add ((hAm.comp (measurable_const.mul measurable_id)).mul
          (measurable_id.pow_const 4)))).pow_const 5)).aestronglyMeasurable
  have hI : Integrable (fun s : ℝ => 2 * M * max 1 ((√c)^5)⁻¹ / (1 + s^2)) := by
    simpa only [div_eq_mul_inv] using
      integrable_inv_one_add_sq.const_mul (2 * M * max 1 ((√c)^5)⁻¹)
  have hlim (s : ℝ) : Tendsto
      (fun n => quarticSourceKernel s (A (r n * s)) (B (r n * s))) atTop
      (𝓝 (quarticSourceKernel s (A 0) (B 0))) := by
    have ht : Tendsto (fun n => r n * s) atTop (𝓝 0) := by simpa using hr.mul_const s
    have hA' := hA₀.tendsto.comp ht
    have hB' := hB₀.tendsto.comp ht
    have ht' := (hA'.mul_const (s^4)).const_add 1
    have hpos : 0 < 1 + A 0 * s^4 := by
      have := hc.trans_le (hA 0)
      positivity
    have hf := Real.continuous_sqrt.continuousAt.tendsto.comp ht'
    exact (hB'.const_mul (s^5)).div (hf.pow 5) (pow_ne_zero _ (Real.sqrt_pos_of_pos hpos).ne')
  have ht := tendsto_integral_of_dominated_convergence _ hD hI
    (fun n => .of_forall fun s => norm_quarticSourceKernel_le hc (hA _) (hB _) _)
    (.of_forall hlim)
  have hOdd (s : ℝ) : quarticSourceKernel (-s) (A 0) (B 0) =
      -quarticSourceKernel s (A 0) (B 0) := by
    simp only [quarticSourceKernel, show (-s)^5 = -(s^5) by ring,
      show (-s)^4 = s^4 by ring, neg_mul, neg_div]
  have hzero : (∫ s : ℝ, quarticSourceKernel s (A 0) (B 0)) = 0 := by
    have hneg := integral_neg_eq_self (f := fun s : ℝ => quarticSourceKernel s (A 0) (B 0)) volume
    simp_rw [hOdd, integral_neg] at hneg
    linarith only [hneg]
  simpa only [hzero] using ht

/-- The same cancellation before rescaling. The center of a fiber can
be translated to zero before invoking this statement. -/
theorem tendsto_integral_regularized_quarticSource {A B : ℝ → ℝ}
    (hAm : Measurable A) (hBm : Measurable B) (hA₀ : ContinuousAt A 0)
    (hB₀ : ContinuousAt B 0) {c M : ℝ} (hc : 0 < c)
    (hA : ∀ t, c ≤ A t) (hB : ∀ t, ‖B t‖ ≤ M) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) :
    Tendsto (fun n => ∫ t : ℝ, (r n)^4 * t^5 * B t /
      (√(t^4 * A t + (r n)^4))^5) atTop (𝓝 0) := by
  refine (tendsto_integral_quarticSourceKernel hAm hBm hA₀ hB₀ hc hA hB hr).congr fun n => ?_
  let F (t : ℝ) := (r n)^4 * t^5 * B t / (√(t^4 * A t + (r n)^4))^5
  have hEq (s : ℝ) : quarticSourceKernel s (A (r n * s)) (B (r n * s)) =
      r n * F (r n * s) := by
    have hs : 0 < 1 + A (r n * s) * s^4 := by
      have := hc.trans_le (hA (r n * s))
      positivity
    have hsqrt : √((r n * s)^4 * A (r n * s) + (r n)^4) =
        (r n)^2 * √(1 + A (r n * s) * s^4) := by
      rw [show (r n * s)^4 * A (r n * s) + (r n)^4 =
        ((r n)^2)^2 * (1 + A (r n * s) * s^4) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    dsimp only [quarticSourceKernel, F]
    rw [hsqrt]
    simp only [mul_pow]
    field_simp [(hrp n).ne', (Real.sqrt_pos_of_pos hs).ne']
  simp_rw [hEq]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (hrp n)),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hrp n).ne', one_mul]

end QG.Scalar.Geometry
