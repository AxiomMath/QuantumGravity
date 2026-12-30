import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierStrictScale
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSignedEnergyBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialWeakFlux

/-! The two signed integral estimates strictly improve both high
bootstrap caps with a cutoff-independent scale threshold. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem eventually_carrierSignedEnergy_strict_bootstrap {C CE CH T b : ℝ}
    (hC : 0 ≤ C) (hCE : 0 ≤ CE) (hCH : 0 ≤ CH) (hT : 0 ≤ T) (hb : 0 < b) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, 0 ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      let μ := weakScale S
      ∀ {r : ℝ}, r ≤ T →
      ∀ (E H : ℝ → ℝ), ContinuousOn E (Ioo (-r) r) → ContinuousOn H (Ioo (-r) r) →
      (∀ t ∈ Ioo (-r) r, 0 ≤ E t ∧ 0 ≤ H t) →
      (∀ t ∈ Ioo (-r) r, E t ≤ CE * μ + C * ∫ r in Ι 0 t, (E r + Q * μ * H r)) →
      (∀ t ∈ Ioo (-r) r, H t ≤ CH * μ ^ 2 + C * μ * ∫ r in Ι 0 t, (E r + H r)) →
      ∀ t ∈ Ioo (-r) r, E t < S ^ b * μ ∧ H t < S ^ b * μ ^ 2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    eventually_carrierGronwall_strict_bootstrap (add_nonneg hCE hCH)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hT hb] with S hS hμ₁ hStrict
  intro Q hQ hQmax μ r hr E H hcE hcH hpos hE hH t ht
  have hμ : 0 < μ := by
    unfold μ weakScale
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hS) _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have ht' : |t| < r := abs_lt.mpr ht
  have hBudget := carrier_coupled_signed_energy_bound hμ hμ₁.le hQ hC hCE hCH E H hcE hcH hpos hE hH ht'
  refine hStrict Q hQ hQmax t (E t) (H t) (ht'.le.trans hr) (hpos t ht).1 (hpos t ht).2 ?_
  refine hBudget.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (add_nonneg hCE hCH))
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg t)
  have hq : 0 ≤ Q * μ ^ 2 := by positivity
  nlinarith only [mul_nonneg hC hq]

end QG.Scalar.Geometry.AuxiliaryPrice
