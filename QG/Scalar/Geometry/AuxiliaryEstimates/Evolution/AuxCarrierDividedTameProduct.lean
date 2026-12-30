import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConvolutionTame
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedAcceleration
import Mathlib.MeasureTheory.Group.Convolution

/-! Move one physical derivative off a product in the shifted divided norm,
so the highest coefficient and rate factors can both be priced in L². -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierDividedRescaledNorm_add_le carrierDividedRescaledNorm_neg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

private local instance carrierDividedTameSFinite : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private local instance carrierDividedTameAddRightInvariant : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

private theorem measurable_cylinderDensity (f : CylinderL2) (l : ℤ) :
    Measurable (fun k => f (l,k)) :=
  (Lp.stronglyMeasurable f).measurable.comp (measurable_const.prodMk measurable_id)

/-- Dividing by the bracket of the shifted physical frequency is a contraction
at every fixed rescaled cylindrical order. -/
theorem carrierDividedRescaledNorm_le_rescaled (ε Q : ℝ) (m : ℕ) (f : CylinderL2) :
    carrierDividedRescaledNorm ε Q m f ≤ carrierRescaledNorm ε m (fun l k => f (l,k)) := by
  unfold carrierDividedRescaledNorm carrierRescaledNorm
  refine eLpNorm_mono (cylinderRescaledMode_measurable ε m (carrierDividedMode_measurable Q
      (measurable_cylinderDensity f))).aestronglyMeasurable fun p => ?_
  let B := bracket (shiftedFrequency Q p.1 p.2)
  have hB : 1 ≤ B := QG.Geometry.one_le_bracket _
  simp only [cylinderRescaledMode, carrierDividedMode, norm_mul, norm_inv, Complex.norm_real]
  change _ * (‖B‖⁻¹ * ‖f p‖) ≤ _ * ‖f p‖
  rw [Real.norm_of_nonneg (zero_le_one.trans hB)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hB))
    (norm_nonneg _)

/-- One complete physical derivative is a contraction into the divided norm,
including at frequencies close to cancellation between phase and envelope. -/
theorem carrierDividedRescaledNorm_derivative_le (ε Q : ℝ) (m : ℕ) (i : Axis)
    (g dg : CylinderL2) (hdg : ⇑dg =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i g) :
    carrierDividedRescaledNorm ε Q m dg ≤ carrierRescaledNorm ε m (fun l k => g (l,k)) := by
  unfold carrierDividedRescaledNorm carrierRescaledNorm
  refine eLpNorm_mono_ae (cylinderRescaledMode_measurable ε m (carrierDividedMode_measurable Q
      (measurable_cylinderDensity dg))).aestronglyMeasurable ?_
  filter_upwards [hdg] with p hp
  let B := bracket (shiftedFrequency Q p.1 p.2)
  have hB : 0 < B := QG.Geometry.bracket_pos _
  have hM : ‖auxModeMultiplier Q i p.1 p.2‖ ≤ B :=
    (norm_auxModeMultiplier_le Q i p.1 p.2).trans (Real.le_sqrt_of_sq_le (by linarith))
  simp only [cylinderRescaledMode, carrierDividedMode, hp, cylinderDerivativeDensity, norm_mul,
    norm_inv, Complex.norm_real]
  change _ * (‖B‖⁻¹ * (‖auxModeMultiplier Q i p.1 p.2‖ * ‖g p‖)) ≤ _
  rw [Real.norm_of_nonneg hB.le, ← mul_assoc B⁻¹, ← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hB).mpr hM)) (norm_nonneg _)

/-- Leibniz on the full Fourier cylinder, expressed with the actual Lp
convolution operators. -/
private theorem cylinderConvolution_derivative_repr (Q : ℝ) (i : Axis)
    (a da : CylinderL1) (g dg : CylinderL2)
    (hda : ⇑da =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a)
    (hdg : ⇑dg =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i g) :
    ⇑(cylinderConvolution a dg + cylinderConvolution da g) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (cylinderConvolution a g) := by
  have hRaw := cylinderConvolution_derivative_ae Q i (Lp.stronglyMeasurable a).measurable
    (Lp.stronglyMeasurable g).measurable (Lp.memLp a) (Lp.memLp g) ((Lp.memLp da).ae_eq hda)
    ((Lp.memLp dg).ae_eq hdg)
  have hA : ⇑(cylinderConvolution a dg) =ᵐ[phaseFrequencyMeasure]
      cylinderConvolutionRaw a (cylinderDerivativeDensity Q i g) :=
    (cylinderConvolution_ae a dg).trans
      (EventuallyEq.of_eq (convolution_congr _ EventuallyEq.rfl hdg))
  have hB : ⇑(cylinderConvolution da g) =ᵐ[phaseFrequencyMeasure]
      cylinderConvolutionRaw (cylinderDerivativeDensity Q i a) g :=
    (cylinderConvolution_ae da g).trans
      (EventuallyEq.of_eq (convolution_congr _ hda EventuallyEq.rfl))
  filter_upwards [Lp.coeFn_add (cylinderConvolution a dg) (cylinderConvolution da g), hRaw,
      hA,hB,cylinderConvolution_ae a g] with p hp hr ha hb hc
  simp only [hp, Pi.add_apply, ha, hb, cylinderDerivativeDensity, hc]
  exact add_comm _ _ |>.trans hr.symm

/-- After division, a differentiated input is priced by two ordinary
products whose highest factors may be kept in L². -/
theorem carrierDividedRescaledNorm_convolution_derivative_le (ε Q : ℝ) (m : ℕ) (i : Axis)
    (a da : CylinderL1) (g dg : CylinderL2)
    (hda : ⇑da =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a)
    (hdg : ⇑dg =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i g) :
    carrierDividedRescaledNorm ε Q m (cylinderConvolution a dg) ≤
      carrierRescaledNorm ε m (fun l k => cylinderConvolution a g (l,k)) +
      carrierRescaledNorm ε m (fun l k => cylinderConvolution da g (l,k)) := by
  let x := cylinderConvolution a dg
  let y := cylinderConvolution da g
  calc
    carrierDividedRescaledNorm ε Q m x = carrierDividedRescaledNorm ε Q m ((x + y) + -y) := by
      rw [add_assoc, add_neg_cancel, add_zero]
    _ ≤ carrierDividedRescaledNorm ε Q m (x + y) + carrierDividedRescaledNorm ε Q m (-y) :=
      carrierDividedRescaledNorm_add_le ε Q m _ _
    _ ≤ _ := by
      rw [carrierDividedRescaledNorm_neg]
      exact add_le_add (carrierDividedRescaledNorm_derivative_le ε Q m i _ _
        (cylinderConvolution_derivative_repr Q i a da g dg hda hdg))
        (carrierDividedRescaledNorm_le_rescaled ε Q m y)

end QG.Scalar.Geometry.AuxiliaryPrice
