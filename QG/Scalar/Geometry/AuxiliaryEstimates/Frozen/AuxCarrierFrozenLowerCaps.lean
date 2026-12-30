import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

/-! The higher cap supplies the lower rescaled norms of the increment
and rates. The frozen entrance has its own weighted L¹ price. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private measurable_cylinderL2Density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

theorem carrierRescaledNorm_scale_order_le {e ε : ℝ} (he : 0 ≤ e) (heε : e ≤ ε)
    {m r : ℕ} (hm : m ≤ r) (v : CylinderL2) :
    carrierRescaledNorm e m (fun l ξ => v (l,ξ)) ≤
      carrierRescaledNorm ε r (fun l ξ => v (l,ξ)) := by
  unfold carrierRescaledNorm
  apply eLpNorm_mono (cylinderRescaledMode_measurable e m (measurable_cylinderL2Density v)).aestronglyMeasurable
  intro p
  let X := 1+(p.1 : ℝ)^2+e^2*‖p.2‖^2
  let Y := 1+(p.1 : ℝ)^2+ε^2*‖p.2‖^2
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 1 ≤ Y := by dsimp only [Y]; nlinarith only [sq_nonneg (p.1:ℝ),mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  have hXY : X ≤ Y := by
    have h₂ := pow_le_pow_left₀ he heε 2
    dsimp only [X,Y]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖p.2‖)]
  have hp := (pow_le_pow_left₀ hX hXY m).trans (pow_le_pow_right₀ hY hm)
  change ‖(↑(X^m) : ℂ)*v p‖ ≤ ‖(↑(Y^r) : ℂ)*v p‖
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hX _),
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hY) _)] using
    mul_le_mul_of_nonneg_right hp (norm_nonneg (v p))

end QG.Scalar.Geometry.AuxiliaryPrice
