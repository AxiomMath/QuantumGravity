import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform rapid decay of the explicit native vector cutoff derivative prices. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry.NativeStageLeakage
open ScalarModel ScalarModel.BH

/-- Every fixed polynomial prefactor is allowed, uniformly over active stages. -/
theorem jetPrice_exp_rapid {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (k : ℕ) (s p : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      C * R ^ s * jetPrice k (r j) D * Real.exp (-(R / 128)) ≤ R ^ (-p) := by
  let A := 8 * ((k : ℝ) + 1) * (1 + 4 * D)
  let B := Real.exp 1 * (A * 4 ^ 3) ^ k
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hPrice {R : ℝ} (hR : 0 < R) {j : ℕ} (hj : active R j) :
      jetPrice k (r j) D ≤ B * R ^ (3 * k : ℕ) := by
    have hr : 0 ≤ r j := by unfold r; positivity
    calc
      jetPrice k (r j) D ≤ Real.exp 1 * (A * (4 * R) ^ 3) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr hj.2 3) hA) k
      _ = B * R ^ (3 * k : ℕ) := by
        dsimp only [B]
        rw [mul_pow (4 : ℝ), ← mul_assoc A, mul_pow, ← pow_mul, mul_assoc]
        ring
  have hLim : Tendsto
      (fun R : ℝ => (C * B) * (R ^ ((3 * k : ℕ) + s + p : ℝ) * Real.exp (-(R / 128))))
      atTop (𝓝 0) := by
    rw [show (fun R : ℝ => (C * B) * (R ^ ((3 * k : ℕ) + s + p : ℝ) * Real.exp (-(R / 128)))) =
      fun R : ℝ => (C * B) * (R ^ ((3 * k : ℕ) + s + p : ℝ) *
        Real.exp (-(1 / 128 : ℝ) * R)) by
          funext R
          rw [show -(R / 128) = -(1 / 128 : ℝ) * R by ring]]
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3 * k : ℕ) + s + p) (1 / 128)
        (by norm_num)).const_mul (C * B)
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hLim).2 1 zero_lt_one]
    with R hR hSmall j hj
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hR p)).mp
  calc
    _ ≤ C * R ^ s * (B * R ^ (3 * k : ℕ)) * Real.exp (-(R / 128)) * R ^ p := by
      gcongr
      exact hPrice hR hj
    _ = (C * B) * (R ^ ((3 * k : ℕ) + s + p : ℝ) * Real.exp (-(R / 128))) := by
      rw [Real.rpow_add hR, Real.rpow_add hR, Real.rpow_natCast]
      ring
    _ ≤ 1 := hSmall.le
    _ = R ^ (-p) * R ^ p := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]

end QG.Scalar.Geometry.NativeStageLeakage
