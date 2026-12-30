import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixTime
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalMultiplierL1

/-! The signed cutoff energy uses only the physical suprema of the
differentiated coefficients. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The exact projected matrix flow has a signed energy inequality with
physical entry bounds on the time derivative and the spatial divergence. -/
theorem abs_deriv_cylinder_matrix_energy_le_physicalSup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℝ) (n : ℕ) (K : Axis → ι → ι → ℝ) (hK : ∀ i a b, K i a b = K i b a)
    (A dA : Axis → ι → ι → CylinderL1)
    (hA : ∀ i a b, A i a b = A i b a)
    (hdA : ∀ i a b, ⇑(dA i a b) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (A i a b))
    (hrealA : ∀ i a b, ModeConjugateSymmetric (fun l ξ => A i a b (l,ξ)))
    (hrealdA : ∀ i a b, ModeConjugateSymmetric (fun l ξ => dA i a b (l,ξ)))
    (B : ℝ → ι → ι → CylinderL1) (dB : ι → ι → CylinderL1)
    (u : ℝ → ι → CylinderL2) (t : ℝ) (v f : ι → CylinderL2)
    (hB : ∀ a b, B t a b = B t b a)
    (hrealB : ∀ a b, ModeConjugateSymmetric (fun l ξ => B t a b (l,ξ)))
    (hdB : ∀ a b, HasDerivAt (fun τ => B τ a b) (dB a b) t)
    (hrealdB : ∀ a b, ModeConjugateSymmetric (fun l ξ => dB a b (l,ξ)))
    (pTime : ι → ι → ℝ) (pSpace : Axis → ι → ι → ℝ)
    (hpTime : ∀ a b, 0 ≤ pTime a b) (hpSpace : ∀ i a b, 0 ≤ pSpace i a b)
    (hSupTime : ∀ a b θ x, ‖(cylinderL1Readout 0 θ x (dB a b)).re‖ ≤ pTime a b)
    (hSupSpace : ∀ i a b θ x, ‖(cylinderL1Readout 0 θ x (dA i a b)).re‖ ≤ pSpace i a b)
    (hu : ∀ a, HasDerivAt (fun τ => u τ a) (v a) t)
    (hflow : ∀ a, (∑ b, cylinderMatrixTimeBlock n (B t) a b (v b)) =
      (∑ i, ∑ b, cylinderCut n (cylinderConvolution (A i a b)
        (cylinderCutDerivative Q n i (cylinderCut n (u t b))))) +
      (∑ i, ∑ b, (K i a b : ℂ) • cylinderCutDerivative Q n i (u t b)) + f a) :
    |deriv (fun τ => ∑ a, ∑ b, (⟪u τ a, cylinderMatrixTimeBlock n (B τ) a b (u τ b)⟫_ℂ).re) t| ≤
      (∑ a, ∑ b, (‖auxFourierNormalization‖⁻¹ * pTime a b) * (‖u t a‖ * ‖u t b‖)) +
        (∑ i, ∑ a, ∑ b, (‖auxFourierNormalization‖⁻¹ * pSpace i a b) * (‖u t a‖ * ‖u t b‖)) +
        2 * (∑ a, ‖u t a‖ * ‖f a‖) := by
  let M (τ : ℝ) := cylinderMatrixTimeBlock n (B τ)
  let M' (a b : ι) := cylinderTimePerturbation n (dB a b)
  have hAdj (i : Axis) (a b : ι) := cylinderConvolution_inner (A i a b)
    (cylinderL1_conjugateSymmetric_ae _ (hrealA i a b))
  have hMd (a b : ι) : HasDerivAt (fun τ => M τ a b) (M' a b) t :=
    hasDerivAt_cylinderMatrixTimeBlock n B a b t _ (hdB a b)
  have hMsym := cylinderMatrixTimeBlock_symm n (B t) hB
    (fun a b => cylinderL1_conjugateSymmetric_ae _ (hrealB a b))
  refine (abs_deriv_cylinder_matrix_energy_le_opNorm Q n K hK A dA hA hdA hAdj
    M M' u t v f hMd hu hMsym hflow).trans ?_
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (cylinderTimePerturbation_norm_le_physicalSup_L1 n _
        (hpTime a b) (hSupTime a b) (hrealdB a b)) (by positivity)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (cylinderConvolution_norm_le_physicalSup_L1 _
        (hpSpace i a b) (hSupSpace i a b) (hrealdA i a b)) (by positivity)

end QG.Scalar.Geometry.AuxiliaryPrice
