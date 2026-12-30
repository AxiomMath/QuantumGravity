import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutoffStability

/-! Strong convergence of the right-hand side of the symmetric cutoff
equation costs one spatial derivative of the cutoff state difference. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private matrixTime_apply_of_fixed from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixDifference
open private cylinderCut_cut_of_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTopTimeSplit
open private norm_cylinderCut_le norm_cylinderCut_sub_cylinderCut_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutoffStability

private theorem norm_cylinderConvolution_apply_le (A : CylinderL1) (u : CylinderL2) :
    ‖cylinderConvolution A u‖ ≤ ‖A‖ * ‖u‖ :=
  ((cylinderConvolution A).le_opNorm u).trans <|
    mul_le_mul_of_nonneg_right (cylinderConvolution_norm_le A) (norm_nonneg u)

private theorem norm_cylinderMatrixTimeVariable_le {ι : Type*} [Fintype ι]
    (B : ι → ι → CylinderL1) (w : ι → CylinderL2) (a : ι) :
    ‖cylinderMatrixTimeVariable B w a‖ ≤ (∑ j, ∑ k, ‖B j k‖) * ‖w‖ := by
  unfold cylinderMatrixTimeVariable
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b, ‖B a b‖ * ‖w‖ := Finset.sum_le_sum fun b _ =>
      (norm_cylinderConvolution_apply_le ..).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm w b) (norm_nonneg _))
    _ = (∑ b, ‖B a b‖) * ‖w‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun j => ∑ b, ‖B j b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)) (norm_nonneg _)

private theorem norm_cylinderMatrixRow_le {ι : Type*} [Fintype ι]
    (K : Axis → ι → ι → ℝ) (A : Axis → ι → ι → CylinderL1)
    (d : Axis → ι → CylinderL2) {D : ℝ} (hD : ∀ i b, ‖d i b‖ ≤ D) (a : ι) :
    ‖cylinderMatrixRow K A d a‖ ≤ (∑ i, ∑ j, ∑ b, (|K i j b| + ‖A i j b‖)) * D := by
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 a)
  unfold cylinderMatrixRow
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, ∑ b, (|K i a b| + ‖A i a b‖) * D := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      refine (norm_add_le ..).trans ?_
      calc
        _ ≤ |K i a b| * ‖d i b‖ + ‖A i a b‖ * ‖d i b‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add_right (norm_cylinderConvolution_apply_le ..) _
        _ = (|K i a b| + ‖A i a b‖) * ‖d i b‖ := (add_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hD i b) (add_nonneg (abs_nonneg _) (norm_nonneg _))
    _ ≤ ∑ i, ∑ j, ∑ b, (|K i j b| + ‖A i j b‖) * D := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun j => ∑ b, (|K i j b| + ‖A i j b‖) * D)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) hD₀)
        (Finset.mem_univ a)
    _ = _ := by simp only [Finset.sum_mul]

/-- The time derivative difference is bounded by the principal spatial
difference, the relative lower-order forcing, and the smaller residual's
projection tail. The time-block margin pays the same factor two at
every cutoff. -/
theorem norm_cylinderMatrixFlow_derivative_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ℕ} (hmn : m ≤ n) (Q : ℝ) (K : Axis → ι → ι → ℝ)
    (Aₙ Aₘ : Axis → ι → ι → CylinderL1) (Bₙ Bₘ : ι → ι → CylinderL1)
    (uₙ uₘ vₙ vₘ fₙ fₘ : ι → CylinderL2)
    (huₘ : ∀ b, cylinderCut m (uₘ b) = uₘ b)
    (hvₙ : ∀ b, cylinderCut n (vₙ b) = vₙ b)
    (hvₘ : ∀ b, cylinderCut m (vₘ b) = vₘ b)
    (hNear : (∑ a, ∑ b, ‖Bₙ a b‖) ≤ 1 / 2)
    (hₙ : ∀ a, (∑ b, cylinderMatrixTimeBlock n Bₙ a b (vₙ b)) =
      cylinderCut n (cylinderMatrixRow K Aₙ (fun i b => cylinderCutDerivative Q n i (uₙ b)) a + fₙ a))
    (hₘ : ∀ a, (∑ b, cylinderMatrixTimeBlock m Bₘ a b (vₘ b)) =
      cylinderCut m (cylinderMatrixRow K Aₘ (fun i b => cylinderCutDerivative Q m i (uₘ b)) a + fₘ a))
    {C D F H : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hH : 0 ≤ H) (s : ℕ)
    (hSpace : (∑ i, ∑ j, ∑ b, (|K i j b| + ‖Aₙ i j b‖)) ≤ C)
    (hGrad : ∀ i b, ‖cylinderCutDerivative Q n i (uₙ b - uₘ b)‖ ≤ D)
    (hForce : ∀ a, ‖cylinderMatrixCutoffForcing Q m K Aₙ Aₘ Bₙ Bₘ uₘ vₘ fₙ fₘ a‖ ≤ F)
    (hResidual : ∀ a, eLpNorm (cylinderWeightedMode s (fun l k =>
      cylinderMatrixCutoffResidual Q m K Aₘ Bₘ uₘ vₘ fₘ a (l,k))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal H) :
    ‖vₙ-vₘ‖ ≤ 2 * (C * D + F + ((1 + (m : ℝ)^2)^s)⁻¹ * H) := by
  let W := vₙ - vₘ
  let X := C * D + F + ((1 + (m : ℝ)^2)^s)⁻¹ * H
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hCut (b : ι) : cylinderCut n (W b) = W b := by
    have hm : cylinderCut n (vₘ b) = vₘ b := by
      rw [← hvₘ b, cylinderCut_cut_of_le hmn, hvₘ b]
    simp only [W, Pi.sub_apply, map_sub, hvₙ b, hm]
  have hW : ‖W‖ ≤ X + (1/2) * ‖W‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    have hEq := cylinderMatrixFlow_difference hmn Q K Aₙ Aₘ Bₙ Bₘ uₙ uₘ vₙ vₘ fₙ fₘ
      huₘ hvₙ hvₘ hₙ hₘ a
    let P := cylinderMatrixRow K Aₙ (fun i b => cylinderCutDerivative Q n i (uₙ b - uₘ b)) a
    let E := cylinderMatrixCutoffForcing Q m K Aₙ Aₘ Bₙ Bₘ uₘ vₘ fₙ fₘ a
    let S := cylinderMatrixCutoffResidual Q m K Aₘ Bₘ uₘ vₘ fₘ a
    change (∑ b, cylinderMatrixTimeBlock n Bₙ a b (W b)) =
      cylinderCut n P + cylinderCut n E + (cylinderCut n S - cylinderCut m S) at hEq
    rw [matrixTime_apply_of_fixed n Bₙ W hCut] at hEq
    rw [eq_sub_of_add_eq hEq]
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · refine (norm_add_le ..).trans (add_le_add ?_ ?_)
      · exact (norm_add_le ..).trans (add_le_add
          ((norm_cylinderCut_le n P).trans ((norm_cylinderMatrixRow_le K Aₙ _ hGrad a).trans
            (mul_le_mul_of_nonneg_right hSpace hD)))
          ((norm_cylinderCut_le n E).trans (hForce a)))
      · exact norm_cylinderCut_sub_cylinderCut_le hmn s S hH (hResidual a)
    · exact (norm_cylinderCut_le n _).trans ((norm_cylinderMatrixTimeVariable_le Bₙ W a).trans
        (mul_le_mul_of_nonneg_right hNear (norm_nonneg _)))
  change ‖W‖ ≤ 2*X
  linarith only [hW]

end QG.Scalar.Geometry.AuxiliaryPrice
