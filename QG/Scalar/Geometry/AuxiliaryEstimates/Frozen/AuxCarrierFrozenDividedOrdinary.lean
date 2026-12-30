import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedRateJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledSourceComparison

/-! At fixed carrier and rescaling, a high divided price supplies the
ordinary low norm for the compression tail. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private bracket_shiftedFrequency_le_rescaled from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedRateJets
open private measurable_cylinderL2Density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

theorem eLpNorm_cylinderWeightedMode_le_divided
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (Q : ℝ)
    {m r : ℕ} (hm : m+1 ≤ r) (v : CylinderL2) :
    eLpNorm (cylinderWeightedMode m (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal ((ε^(2*m))⁻¹) * (ENNReal.ofReal (1+ε⁻¹+|Q|) * carrierDividedRescaledNorm ε Q r v) := by
  refine (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ m 2 (measurable_cylinderL2Density v)).trans
    (mul_le_mul' le_rfl ?_)
  let C := 1+ε⁻¹+|Q|
  let f : ModeDensity := fun l ξ => v (l,ξ)
  let D := cylinderRescaledMode ε r (carrierDividedMode Q f)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  change eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure ≤
    ENNReal.ofReal C * eLpNorm D 2 phaseFrequencyMeasure
  rw [← Real.enorm_of_nonneg hC, ← eLpNorm_const_smul]
  apply eLpNorm_mono (cylinderRescaledMode_measurable ε m
    (measurable_cylinderL2Density v)).aestronglyMeasurable
  intro p
  let X := 1+(p.1 : ℝ)^2+ε^2*‖p.2‖^2
  have hX : 1 ≤ X := by dsimp only [X]; nlinarith only [sq_nonneg (p.1:ℝ),mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  have hX₀ := zero_le_one.trans hX
  let B := bracket (shiftedFrequency Q p.1 p.2)
  have hB : 0 < B := zero_lt_one.trans_le (QG.Geometry.one_le_bracket _)
  have hBX : B ≤ C*X :=
    (bracket_shiftedFrequency_le_rescaled hε Q p).trans
      (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨hX₀,by nlinarith only [mul_nonneg hX₀ (sub_nonneg.mpr hX)]⟩) hC)
  change ‖(↑(X^m) : ℂ)*f p.1 p.2‖ ≤ ‖C • ((↑(X^r) : ℂ)*((↑B : ℂ)⁻¹*f p.1 p.2))‖
  rw [norm_smul, Real.norm_of_nonneg hC]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hX₀ _),
    norm_inv, Real.norm_of_nonneg hB.le]
  apply (mul_le_mul_iff_of_pos_right hB).mp
  calc
    (X^m*‖f p.1 p.2‖)*B ≤ (X^m*‖f p.1 p.2‖)*(C*X) :=
      mul_le_mul_of_nonneg_left hBX (by positivity)
    _ = C*X^(m+1)*‖f p.1 p.2‖ := by rw [pow_succ]; ring
    _ ≤ C*X^r*‖f p.1 p.2‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hm) hC) (norm_nonneg _)
    _ = (C*(X^r*(B⁻¹*‖f p.1 p.2‖)))*B := by field_simp

end QG.Scalar.Geometry.AuxiliaryPrice
