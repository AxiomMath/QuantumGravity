import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFloors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform stage envelopes for the prescribed physical occupation caps. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

/-- The rounding error from the integer cap is covered by the same
stage price, uniformly in the dyadic radius. -/
theorem wickVertexDyadic_capStageBound {r j : ℝ} (hr : 2 ≤ r) (hj : 3 ≤ j)
    (hjMax : j ≤ 1+Real.log (1+r)) {cap : ℕ}
    (hcap : (cap : ℝ) ≤ 2*r^2*j^(-1/8 : ℝ)) :
    Real.sqrt ((cap : ℝ)+1)/r ≤ Real.sqrt 3 * j^(-1/16 : ℝ) := by
  have hr₀ : 0 < r := by linarith
  have hj₀ : 0 < j := by linarith
  have hj₁ : 1 ≤ j := by linarith
  have hJR : j ≤ r^2 := by
    have hLog := Real.log_le_sub_one_of_pos (show 0 < 1+r by positivity)
    have hR := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+1 by positivity)
    nlinarith
  have hOne : 1 ≤ r^2*j^(-1/8 : ℝ) := by
    rw [show (-1/8 : ℝ) = -(1/8) by ring, Real.rpow_neg hj₀.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hj₀ _)).mpr
      ((Real.rpow_le_self_of_one_le hj₁ (by norm_num)).trans hJR)
  have hUpper : (cap : ℝ)+1 ≤ 3*r^2*j^(-1/8 : ℝ) := by linarith
  apply (div_le_iff₀ hr₀).mpr
  apply (Real.sqrt_le_sqrt hUpper).trans_eq
  rw [Real.sqrt_mul (by positivity : 0 ≤ 3*r^2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
    Real.sqrt_sq hr₀.le, Real.sqrt_eq_rpow (j^(-1/8 : ℝ)), ← Real.rpow_mul hj₀.le]
  norm_num
  ring

/-- Fixed powers of the stage length times the physical stage decay
tend to zero as the beginning stage is raised. -/
theorem wickVertexDyadic_graphStage_tendsto (m : ℕ) :
    Tendsto (fun j : ℝ => wickVertexDyadicStageLength j ^ m * (Real.sqrt 3 * j^(-1/16 : ℝ)))
      atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (show (0 : ℝ) < 1/16 by norm_num)).tendsto_div_nhds_zero
  have hUpper : Tendsto (fun j : ℝ => (3^m * Real.sqrt 3) * (Real.log j ^ (m : ℝ) / j^(1/16 : ℝ)))
      atTop (𝓝 0) := by simpa only [mul_zero] using h.const_mul (3^m * Real.sqrt 3)
  apply squeeze_zero' _ _ hUpper
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with j hj
    have hLog : 0 ≤ Real.log j := Real.log_nonneg hj
    have hℓ : 0 ≤ wickVertexDyadicStageLength j := by
      unfold wickVertexDyadicStageLength
      have hlog := Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)
      linarith
    positivity
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)]
      with j hj hj₀
    have hLog : 0 ≤ Real.log j := zero_le_one.trans hj
    have hℓ : 0 ≤ wickVertexDyadicStageLength j := by
      unfold wickVertexDyadicStageLength
      have hlog := Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)
      linarith
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+Real.log j by positivity)
    have hℓ' : wickVertexDyadicStageLength j ≤ 3 * Real.log j := by
      unfold wickVertexDyadicStageLength
      linarith
    rw [Real.rpow_natCast, show (-1/16 : ℝ) = -(1/16) by ring, Real.rpow_neg hj₀.le]
    calc
      _ ≤ (3*Real.log j)^m * (Real.sqrt 3 * (j^(1/16 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hℓ hℓ' m) (by positivity)
      _ = _ := by rw [mul_pow]; ring

/-- For any prescribed positive allowance, every later admissible
stage meets it, independently of the thresholds and the dyadic radius. -/
theorem wickVertexDyadic_graphStage_uniform (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℝ, 3 ≤ j₀ ∧
    ∀ {r j : ℝ}, 2 ≤ r → j₀ ≤ j → j ≤ 1+Real.log (1+r) →
    ∀ {cap : ℕ}, (cap : ℝ) ≤ 2*r^2*j^(-1/8 : ℝ) →
      wickVertexDyadicStageLength j ^ m * Real.sqrt ((cap : ℝ)+1)/r ≤ ε := by
  have h := (wickVertexDyadic_graphStage_tendsto m).eventually_le_const hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  refine ⟨max 3 T, le_max_left _ _, fun {r j} hr hj hjMax {cap} hcap => ?_⟩
  have hj₃ := (le_max_left 3 T).trans hj
  have hj₁ : 1 ≤ j := by linarith
  have hLg : 0 ≤ Real.log j := Real.log_nonneg hj₁
  have hℓ : 0 ≤ wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    have hlog := Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)
    linarith
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (wickVertexDyadic_capStageBound hr hj₃ hjMax hcap)
    (pow_nonneg hℓ _)).trans (hT j ((le_max_right 3 T).trans hj))

end QG.Scalar.Fields
