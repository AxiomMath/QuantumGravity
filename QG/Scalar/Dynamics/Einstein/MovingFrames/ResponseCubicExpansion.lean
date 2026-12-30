import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubic

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- A cubic remainder on the strength window gives the quadratic
expansion at zero for each sufficiently large scale. -/
theorem ResponseCubic.expansion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ResponseScale} {F : ℕ → ℝ → X} {d e : ℕ → X} (h : ResponseCubic s F d e) :
    ∀ᶠ n in atTop, ResponseExpansion (F n) (d n) (e n) := by
  obtain ⟨k, hCubic⟩ := h
  filter_upwards [hCubic, s.large.eventually_gt_atTop 0] with n hn hL
  let C := (s.L n)^k
  let r (t : ℝ) := F n t - F n 0 - t • d n - (t^2 / 2 : ℝ) • e n
  have hAbs : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hWindow := hAbs.eventually_lt_const (inv_pos.mpr hL)
  have hRate : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero] using hAbs.const_mul C
  have hError : Tendsto (fun t : ℝ => (t^2)⁻¹ • r t) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hRate
    filter_upwards [self_mem_nhdsWithin, hWindow] with t ht hSmall
    have ht₀ : t ≠ 0 := ht
    have hAbs₀ := abs_ne_zero.mpr ht₀
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
    calc
      _ ≤ (|t|^2)⁻¹ * (C * |t|^3) :=
        mul_le_mul_of_nonneg_left (hn t hSmall.le) (by positivity)
      _ = C * |t| := by field_simp
  unfold ResponseExpansion
  have hLimit := hError.add (tendsto_const_nhds (x := (1/2 : ℝ) • e n))
  rw [zero_add] at hLimit
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : t ≠ 0 := ht
  have hFactor : (t^2)⁻¹ * (t^2 / 2) = 1/2 := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ht₀), one_mul, one_div]
  dsimp only [r]
  rw [smul_sub, smul_smul, hFactor, sub_add_cancel]

end QG.Scalar.Fields
