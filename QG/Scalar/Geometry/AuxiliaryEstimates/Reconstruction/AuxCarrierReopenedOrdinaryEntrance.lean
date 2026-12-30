import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedOfferFourierEntrance

/-! The ordinary developed-rate budget on the literal reopened entrance. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5500000 in
/-- The literal changed Fourier slot densities retain the ordinary
reopening loss through order twenty. The same multiplier works in
both Cauchy rows and precedes the scale and every profile. -/
theorem exists_eventually_reopenedFourier_ordinary_entrance_bounds (c : Constants)
    {K J Jφ : ℝ≥0∞} (hK : K < ∞) (hJ : J < ∞) (hJφ : Jφ < ∞)
    {α ξ κ : ℝ} (hα : 0 ≤ α) (hξ : ξ ≤ α) (hκ : κ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop,
      K*reopenedFourierValueBudget c J Jφ S α ξ κ ≤ ENNReal.ofReal (C*S^α*weakScale S^2) ∧
      K*reopenedFourierRateBudget c J S α ξ κ ≤ ENNReal.ofReal (C*S^α*weakScale S) := by
  let D := freeCarrierConstant c
  let C := K * (J + D + affineValueConstant + (Jφ + 1) + affineRateConstant)
  have hC : C < ∞ := by
    exact ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hJ,freeCarrierConstant_lt_top c⟩,affineValueConstant_lt_top⟩,
        ENNReal.add_lt_top.mpr ⟨hJφ,ENNReal.one_lt_top⟩⟩,affineRateConstant_lt_top⟩)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_weakScale_power hκ).eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    weakScale_tendsto_zero.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with
      S hS hRadius hμ₁
  let μ := weakScale S
  let X := S^α * μ^2
  let Y := S^α * μ
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hS₀ _)
    (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hSmallScale : μ^2 ≤ μ := by
    simpa only [pow_two, one_mul] using (mul_le_mul_of_nonneg_right hμ₁ hμ.le)
  have hXY : X ≤ Y := mul_le_mul_of_nonneg_left hSmallScale (Real.rpow_nonneg hS₀.le _)
  have hPow : μ^2 * S^ξ ≤ X := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS.le hξ) (sq_nonneg μ)
  have hρ : carrierReopenRadius S κ ≤ X := by
    calc
      _ = μ^2 * (S^κ * μ) / 14 := by dsimp only [carrierReopenRadius, μ]; ring
      _ ≤ μ^2 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 14)]
        exact (mul_le_of_le_one_right (sq_nonneg μ) hRadius).trans
          (le_mul_of_one_le_right (sq_nonneg μ) (by norm_num))
      _ ≤ X := le_mul_of_one_le_left (sq_nonneg μ) (Real.one_le_rpow hS.le hα)
  have hB : K * reopenedFourierValueBudget c J Jφ S α ξ κ ≤ C * ENNReal.ofReal X := by
    dsimp only [reopenedFourierValueBudget, periodicValueBall, carrierOfferValueBudget, carrierRestartBudget, C]
    rw [mul_max, mul_assoc]
    apply max_le
    · apply mul_le_mul' le_rfl
      calc
        _ ≤ J*ENNReal.ofReal X + D*ENNReal.ofReal X + affineValueConstant*ENNReal.ofReal X :=
          add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPow)))
            (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hρ))
        _ = (J + D + affineValueConstant) * ENNReal.ofReal X := by rw [add_mul, add_mul]
        _ ≤ (J+D+affineValueConstant+(Jφ+1)+affineRateConstant)*ENNReal.ofReal X := by
          exact mul_le_mul' (le_self_add.trans le_self_add) le_rfl
    · rw [show S^α * weakScale S^2 = X from rfl]
      apply mul_le_mul' le_rfl
      calc
        _ ≤ Jφ*ENNReal.ofReal X + 1*ENNReal.ofReal X := by
          rw [one_mul]
          exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hPow)
        _ = (Jφ+1)*ENNReal.ofReal X := by rw [add_mul]
        _ ≤ (J+D+affineValueConstant+(Jφ+1)+affineRateConstant)*ENNReal.ofReal X := by
          exact mul_le_mul' ((le_add_self : _ ≤ (J+D+affineValueConstant)+(Jφ+1)).trans le_self_add) le_rfl
  have hW : K * reopenedFourierRateBudget c J S α ξ κ ≤ C * ENNReal.ofReal Y := by
    dsimp only [reopenedFourierRateBudget, periodicRateBall, carrierOfferRateBudget, carrierRestartBudget, C]
    rw [mul_assoc]
    apply mul_le_mul' le_rfl
    calc
      _ ≤ J*ENNReal.ofReal Y + D*ENNReal.ofReal Y + affineRateConstant*ENNReal.ofReal Y :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hPow.trans hXY))))
          (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hρ.trans hXY)))
      _ = (J+D+affineRateConstant)*ENNReal.ofReal Y := by rw [add_mul, add_mul]
      _ ≤ (J+D+affineValueConstant+(Jφ+1)+affineRateConstant)*ENNReal.ofReal Y := by
        exact mul_le_mul'
          (add_le_add (le_self_add.trans le_self_add : J+D ≤ J+D+affineValueConstant+(Jφ+1)) le_rfl) le_rfl
  rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hB hW
  constructor
  · exact hB.trans_eq (congrArg ENNReal.ofReal (by dsimp only [X,μ]; ring))
  · exact hW.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Y,μ]; ring))

end QG.Scalar.Geometry.AuxiliaryPrice
