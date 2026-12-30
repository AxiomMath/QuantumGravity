import QG.ScalarModel.BlackHoles.ClockScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Rate comparison on the actual active-stage range. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Geometry.NativeCountRates
open ScalarModel ScalarModel.BH

/-- A polynomial prefactor leaves the active-stage cutoff error rapid
in the physical parameter `R`. -/
theorem count_exp_dominates (a p : ℝ) :
    ∀ᶠ R : ℝ in atTop, R ^ a * Real.exp (-(R / 32)) ≤ R ^ (-p) := by
  have hlim : Tendsto (fun R : ℝ => R ^ (a + p) * Real.exp (-(R / 32))) atTop (𝓝 0) := by
    have he : (fun R : ℝ => R ^ (a + p) * Real.exp (-(R / 32))) =
        fun R => R ^ (a + p) * Real.exp (-(1 / 32 : ℝ) * R) := by
      funext R
      rw [show -(R / 32) = -(1 / 32 : ℝ) * R by ring]
    rw [he]
    exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + p) (1 / 32) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hlim).2 1 zero_lt_one] with R hR hSmall
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hR p)).1
  calc
    R ^ a * Real.exp (-(R / 32)) * R ^ p = R ^ (a + p) * Real.exp (-(R / 32)) := by
      rw [mul_right_comm, ← Real.rpow_add hR]
    _ ≤ 1 := hSmall.le
    _ = R ^ (-p) * R ^ p := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]

/-- These simple quantitative headroom prices imply the margin used
by the exponential estimate. -/
theorem scaled_count_margin {r edge η : ℝ} (hr : 0 < r)
    (he : edge ≤ r ^ (1 / 3 : ℝ)) (hη : r ^ (-1 / 3 : ℝ) ≤ η) : edge ≤ r * η^2 := by
  have hp : 0 ≤ r ^ (-1 / 3 : ℝ) := Real.rpow_nonneg hr.le _
  calc
    edge ≤ r ^ (1 / 3 : ℝ) := he
    _ = r * (r ^ (-1 / 3 : ℝ))^2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr.le, mul_comm r, ← Real.rpow_add_one hr.ne']
      congr 1
      norm_num
    _ ≤ r * η^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hη 2) hr.le

/-- A subpower symbol price times the quadratic mesh bias has the
corresponding physical rate on every active stage. -/
theorem active_middle_rate {R C δ : ℝ} {j : ℕ} (hR : 0 < R) (ha : active R j)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hPrice : C ≤ (r j) ^ δ) :
    ((r j)⁻¹)^2 * C ≤ 16 * 4 ^ δ * R ^ (-2 + δ) := by
  have hr : 0 < r j := by unfold r; positivity
  have hLow : (r j)⁻¹ ≤ 4 * R⁻¹ := by
    rw [← div_eq_mul_inv, ← inv_div, inv_le_inv₀ hr (by positivity)]
    exact ha.1
  have hHigh : (r j) ^ δ ≤ (4 * R) ^ δ := Real.rpow_le_rpow hr.le ha.2 hδ
  calc
    _ ≤ (4 * R⁻¹)^2 * (4 * R)^δ :=
      mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hLow 2) (hPrice.trans hHigh) hC (by positivity)
    _ = _ := by
      have hPow : (R⁻¹)^2 * R^δ = R ^ (-2 + δ) := by
        rw [← Real.rpow_two (R⁻¹), ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hR]
      rw [Real.mul_rpow (by norm_num) hR.le, mul_pow, ← hPow]
      ring

end QG.Scalar.Geometry.NativeCountRates
