import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve

/-! The residual difference has cubic size from the old linear rate
price and the quadratic low additions. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Bounds in the original mode norms give a cubic centre cost. The
coefficients may carry the subpower losses of the developed source. -/
theorem periodicResidualDifferenceSize_cubic (c : Constants) (s : ℕ)
    {K h w dh dw μ H W D R : ℝ≥0∞} (hμ : μ ≤ 1)
    (hh : h ≤ H * μ^2) (hw : w ≤ W * μ)
    (hdh : dh ≤ D * μ^2) (hdw : dw ≤ R * μ^2) :
    periodicResidualDifferenceSize c s K h w dh dw ≤
      periodicResidualDifferenceSize c s K H W D R * μ^3 := by
  have hμ₂ : μ^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left' hμ 2
  have hSmall : h ≤ H := hh.trans (mul_le_of_le_one_right bot_le hμ₂)
  have hC := valueResidualConstant_mono c s
    (add_le_add_left (mul_le_mul_right hSmall K) 1)
  have hV (a b A B : ℝ≥0∞) (ha : a ≤ A * μ) (hb : b ≤ B * μ^2) :
      a * b ≤ (A * B) * μ^3 :=
    (mul_le_mul' ha hb).trans_eq (by ring)
  have hQuad : K * dh * (w * w) ≤ (K * D * (W * W)) * μ^3 := by
    calc
      _ ≤ K * (D * μ^2) * ((W * μ) * (W * μ)) :=
        mul_le_mul' (mul_le_mul_right hdh K) (mul_le_mul' hw hw)
      _ = (K * D * (W * W)) * μ^3 * μ := by ring
      _ ≤ _ := mul_le_of_le_one_right bot_le hμ
  have hF₁ : K * h * dw ≤ (K * H * R) * μ^3 := by
    calc
      _ ≤ K * (H * μ^2) * (R * μ^2) :=
        mul_le_mul' (mul_le_mul_right hh K) hdw
      _ = (K * H * R) * μ^3 * μ := by ring
      _ ≤ _ := mul_le_of_le_one_right bot_le hμ
  have hF₂ : K * dh * w ≤ (K * D * W) * μ^3 :=
    (mul_le_mul' (mul_le_mul_right hdh K) hw).trans_eq (by ring)
  have hVal : w * dw + dw * w + K * dh * (w * w) ≤
      (W * R + R * W + K * D * (W * W)) * μ^3 := by
    rw [add_mul, add_mul, mul_comm dw w, mul_comm R W]
    exact add_le_add (add_le_add (hV w dw W R hw hdw) (hV w dw W R hw hdw)) hQuad
  have hFlux : K * h * dw + K * dh * w ≤ (K * H * R + K * D * W) * μ^3 := by
    rw [add_mul]
    exact add_le_add hF₁ hF₂
  unfold periodicResidualDifferenceSize
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ residualValueInverseConstant c *
          (valueResidualConstant c s (K * H + 1) * ((W * R + R * W + K * D * (W * W)) * μ^3)) :=
        mul_le_mul_right (mul_le_mul' hC hVal) _
      _ = _ := by simp only [mul_assoc]
  · calc
      _ ≤ residualFluxInverseConstant c * (fluxResidualConstant s *
          ((K * H * R + K * D * W) * μ^3)) :=
        mul_le_mul_right (mul_le_mul_right hFlux _) _
      _ = _ := by simp only [mul_assoc]

end QG.Scalar.Geometry.AuxiliaryPrice
