import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleKernelLimit
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Expand the coefficient only in the subspace tested by the endpoint waves. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open private middleEndpointKernel middleEndpointKernel_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleKernelLimit

variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
  {μ : Measure A} {ν : Measure B} {ρ : Measure X}
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

/-- Test membership in the coefficient subspace using the original shared spectator. -/
def responseCalibration_middleEndpoint {f : A × X → ℂ} {g : B × X → ℂ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ)) :
    Lp ℂ 2 (μ.prod ν) :=
  (middleEndpointKernel_memLp hf hg).toLp (middleEndpointKernel ρ f g)

/-- Only the orthogonal projection of the Cartesian coefficient onto the
endpoint's closed subspace enters the matrix. Its coordinates are the
unprojected coefficient's inner products against that basis. -/
theorem responseCalibration_middleFunctional_hasSum_projected {T : Type*}
    {f : A × X → ℂ} {g : B × X → ℂ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ))
    {U : Submodule ℂ (Lp ℂ 2 (μ.prod ν))} [CompleteSpace U]
    (basis : HilbertBasis T ℂ U) (hU : responseCalibration_middleEndpoint hf hg ∈ U)
    (K : Lp ℂ 2 (μ.prod ν)) :
    HasSum (fun i =>
      ⟪(basis i : Lp ℂ 2 (μ.prod ν)), K⟫_ℂ *
        responseCalibration_middleFunctional hf hg (basis i))
      (responseCalibration_middleFunctional hf hg K) := by
  have h := ((responseCalibration_middleFunctional hf hg).comp U.subtypeL).hasSum
    (basis.hasSum_orthogonalProjectionOnto K)
  have he : responseCalibration_middleFunctional hf hg (U.orthogonalProjectionOnto K) =
      responseCalibration_middleFunctional hf hg K := by
    simp only [responseCalibration_middleFunctional, innerSL_apply_apply]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨_, hU⟩ K
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_smul, smul_eq_mul, he]
    using h

/-- Split an exact convergent matrix expansion into its finite retained
coefficient and the full difference series. -/
theorem responseCalibration_middle_sum_split {T : Type*} (R : Finset T)
    {a a₀ : T → ℂ} {v : ℂ}
    (h : HasSum a v) (hSupport : ∀ i ∉ R, a₀ i = 0) :
    v = (∑ i ∈ R, a₀ i) + ∑' i, (a i - a₀ i) := by
  have h₀ : HasSum a₀ (∑ i ∈ R, a₀ i) := hasSum_sum_of_ne_finset_zero hSupport
  have hTail := h.sub h₀
  rw [hTail.tsum_eq, add_sub_cancel]

end QG.Scalar.Fields
