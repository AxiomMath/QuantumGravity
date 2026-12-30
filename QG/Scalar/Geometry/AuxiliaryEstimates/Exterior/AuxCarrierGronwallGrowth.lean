import QG.ScalarModel.LabGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The carrier scale appearing in the coupled energy inequalities has
subpolynomial Grönwall growth on every fixed signed interval. -/

noncomputable section
open Filter QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem mul_weakScale_sq_le {S Q : ℝ} (hS : 1 < S)
    (hQ : Q ≤ S * Real.log S ^ (1 / 20 : ℝ)) :
    Q * weakScale S ^ 2 ≤ Real.log S ^ (1 / 4 : ℝ) := by
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hSsq : (S ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = S⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hS₀.le]
    norm_num [Real.rpow_neg_one]
  have hlogsq : (Real.log S ^ (1 / 10 : ℝ)) ^ (2 : ℕ) = Real.log S ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog.le]
    norm_num
  calc
    _ ≤ (S * Real.log S ^ (1 / 20 : ℝ)) * weakScale S ^ 2 :=
      mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
    _ = (S * S⁻¹) * (Real.log S ^ (1 / 20 : ℝ) * Real.log S ^ (1 / 5 : ℝ)) := by
      rw [weakScale, mul_pow, hSsq, hlogsq]
      ring
    _ = _ := by
      rw [mul_inv_cancel₀ hS₀.ne', one_mul, ← Real.rpow_add hlog]
      norm_num

/-- For every positive exponent, the normalized energy Grönwall factor
is eventually below that power of the design scale, uniformly over the
allowed carrier frequencies. -/
theorem eventually_exp_carrierGronwall_le_rpow {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop, ∀ Q ≤ S * Real.log S ^ (1 / 20 : ℝ),
      Real.exp (C * (1 + Q * weakScale S ^ 2)) ≤ S ^ δ := by
  have hlogInv := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlogNeg := (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp
    Real.tendsto_log_atTop
  have hlim : Tendsto (fun S : ℝ => (Real.log S)⁻¹ + Real.log S ^ (-3 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, zero_add] using hlogInv.add hlogNeg
  have hsmall := hlim.eventually_lt_const (div_pos hδ (by positivity : 0 < C + 1))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall] with S hS hS'
  intro Q hQ
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hsum : 0 ≤ (Real.log S)⁻¹ + Real.log S ^ (-3 / 4 : ℝ) := by positivity
  have hmul : C * ((Real.log S)⁻¹ + Real.log S ^ (-3 / 4 : ℝ)) ≤ δ := by
    have h := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hS'
    nlinarith
  have hsplit : Real.log S * ((Real.log S)⁻¹ + Real.log S ^ (-3 / 4 : ℝ)) =
      1 + Real.log S ^ (1 / 4 : ℝ) := by
    rw [mul_add, mul_inv_cancel₀ hlog.ne']
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one (Real.log S)]
    rw [← Real.rpow_add hlog]
    norm_num
  rw [Real.rpow_def_of_pos hS₀]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ C * (1 + Real.log S ^ (1 / 4 : ℝ)) := by
      gcongr
      exact mul_weakScale_sq_le hS hQ
    _ = (Real.log S) * (C * ((Real.log S)⁻¹ + Real.log S ^ (-3 / 4 : ℝ))) := by rw [← hsplit]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul hlog.le

end QG.Scalar.Geometry.AuxiliaryPrice
