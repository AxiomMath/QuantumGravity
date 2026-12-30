import QG.Scalar.Scattering.PairComparison.PairScaleLog

/-! The logarithmic pair bound remains uniform down to zero invariant
mass, even when the invariant mass is much smaller than the lab cutoff. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering

theorem pair_log_at_smaller_scale {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hs : s ≤ 1) (n : ℕ) :
    r * (1 + Real.log (2 / r^2))^n ≤
      (2^n * n.factorial * Real.sqrt (2 * Real.exp 1)) *
        s * (1 + Real.log (2 / s^2))^n := by
  have hs₀ := hr.trans_le hrs
  let z := (r / s)^2
  have hz₀ : 0 < z := pow_pos (div_pos hr hs₀) _
  have hz₁ : z ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg hr.le hs₀.le) ((div_le_one hs₀).mpr hrs) 2
  let Jr := 1 + Real.log (2 / r^2)
  let Js := 1 + Real.log (2 / s^2)
  let Jz := 1 + Real.log (2 / z)
  have hjr : 0 ≤ Jr := by
    have h : Real.log (2/r^2) ≥ 0 :=
      Real.log_nonneg ((one_le_div (pow_pos hr 2)).mpr
        ((pow_le_one₀ hr.le (hrs.trans hs)).trans (by norm_num)))
    dsimp only [Jr]
    linarith
  have hjs : 1 ≤ Js := le_add_of_nonneg_right
    (Real.log_nonneg ((one_le_div (pow_pos hs₀ 2)).mpr
      ((pow_le_one₀ hs₀.le hs).trans (by norm_num))))
  have he : Jr = Js + Real.log z⁻¹ := by
    have h : (2 / r^2 : ℝ) = (2 / s^2) * z⁻¹ := by
      dsimp only [z]
      field_simp
    dsimp only [Jr]
    rw [h, Real.log_mul (by positivity) (by positivity)]
    unfold Js
    ring
  have hlog0 : 0 ≤ Real.log z⁻¹ := Real.log_nonneg ((one_le_inv₀ hz₀).mpr hz₁)
  have hlog : Real.log z⁻¹ ≤ Real.log (2/z) := by
    apply Real.log_le_log (inv_pos.mpr hz₀)
    exact (le_div_iff₀ hz₀).mpr (by rw [inv_mul_cancel₀ hz₀.ne']; norm_num)
  have hj : Jr ≤ Js * Jz := by
    rw [he]
    calc
      _ ≤ Js + Js * Real.log z⁻¹ := add_le_add le_rfl (le_mul_of_one_le_left hlog0 hjs)
      _ ≤ Js * Jz := by
        dsimp only [Jz]
        rw [mul_add, mul_one]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hjs))
  have hsqrt : Real.sqrt z = r / s := Real.sqrt_sq (div_nonneg hr.le hs₀.le)
  let L : ℝ := 2^n * n.factorial * Real.sqrt (2 * Real.exp 1)
  calc
    r * Jr^n ≤ r * (Js * Jz)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hjr hj _) hr.le
    _ = (s * Js^n) * (Real.sqrt z * Jz^n) := by
      rw [hsqrt, mul_pow]
      field_simp
    _ ≤ (s * Js^n) * L := mul_le_mul_of_nonneg_left
      (sqrt_mul_one_add_log_two_div_pow_le ⟨hz₀,hz₁⟩ n) (by positivity)
    _ = _ := by ring

end QG.Scalar.Scattering
