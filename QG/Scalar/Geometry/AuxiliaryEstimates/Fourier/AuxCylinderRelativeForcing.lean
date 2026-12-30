import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutoffStability

/-! An ordinary L² cost for the coefficient part of the two-cutoff
forcing. The retained rates need only their Fourier L¹ norms. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Young's inequality with the L² norm paid by the left Fourier input. -/
theorem enorm_cylinderConvolution_le_right (A : CylinderL1) (v : CylinderL2) :
    ‖cylinderConvolution A v‖ₑ ≤ eLpNorm (⇑A) 2 phaseFrequencyMeasure *
      eLpNorm (⇑v) 1 phaseFrequencyMeasure := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (cylinderConvolution_ae A v)]
  exact cylinderConvolutionRaw_bound_right
    (Lp.stronglyMeasurable A).measurable (Lp.stronglyMeasurable v).measurable

private theorem cylinderMatrixRow_sub_coefficients {ι : Type*} [Fintype ι]
    (K : Axis → ι → ι → ℝ) (A B : Axis → ι → ι → CylinderL1)
    (d : Axis → ι → CylinderL2) (a : ι) :
    cylinderMatrixRow K A d a - cylinderMatrixRow K B d a =
      ∑ i, ∑ b, cylinderConvolution (A i a b - B i a b) (d i b) := by
  simp only [cylinderMatrixRow, ← Finset.sum_sub_distrib, add_sub_add_left_eq_sub,
    map_sub, sub_apply]

private theorem cylinderMatrixTimeVariable_sub_coefficients {ι : Type*} [Fintype ι]
    (A B : ι → ι → CylinderL1) (v : ι → CylinderL2) (a : ι) :
    cylinderMatrixTimeVariable A v a - cylinderMatrixTimeVariable B v a =
      ∑ b, cylinderConvolution (A a b - B a b) (v b) := by
  simp only [cylinderMatrixTimeVariable, ← Finset.sum_sub_distrib, map_sub, sub_apply]

/-- The exact nonlinear difference row is bounded in cylindrical L²
by differences of the actual coefficients tested on the smaller orbit.
The flat part cancels, and no derivative falls on the coefficient
difference. -/
theorem enorm_cylinderMatrixCutoffForcing_le {ι : Type*} [Fintype ι] (Q : ℝ) (m : ℕ)
    (K : Axis → ι → ι → ℝ) (Aₙ Aₘ : Axis → ι → ι → CylinderL1)
    (Bₙ Bₘ : ι → ι → CylinderL1) (u v fₙ fₘ : ι → CylinderL2) (a : ι) :
    ‖cylinderMatrixCutoffForcing Q m K Aₙ Aₘ Bₙ Bₘ u v fₙ fₘ a‖ₑ ≤
      ‖fₙ a - fₘ a‖ₑ +
        (∑ i, ∑ b, eLpNorm (⇑(Aₙ i a b - Aₘ i a b)) 2 phaseFrequencyMeasure *
          eLpNorm (⇑(cylinderCutDerivative Q m i (u b))) 1 phaseFrequencyMeasure) +
        (∑ b, eLpNorm (⇑(Bₘ a b - Bₙ a b)) 2 phaseFrequencyMeasure *
          eLpNorm (⇑(v b)) 1 phaseFrequencyMeasure) := by
  rw [cylinderMatrixCutoffForcing, cylinderMatrixRow_sub_coefficients,
    cylinderMatrixTimeVariable_sub_coefficients]
  refine (enorm_add_le _ _).trans ?_
  apply add_le_add
  · refine (enorm_add_le _ _).trans ?_
    apply add_le_add le_rfl
    apply (enorm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => (enorm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => enorm_cylinderConvolution_le_right _ _)
  · exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => enorm_cylinderConvolution_le_right _ _)

end QG.Scalar.Geometry.AuxiliaryPrice
