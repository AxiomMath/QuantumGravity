import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleProjection

/-! The endpoint subspace may be tested after restricting to the active support. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open private middleEndpointKernel middleEndpointKernel_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleKernelLimit

variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
  {μ : Measure A} {ν : Measure B} {ρ : Measure X}
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

/-- Only the part of the endpoint pairing on the active support is used. -/
def responseCalibration_middleSupportedEndpoint {f : A × X → ℂ} {g : B × X → ℂ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ))
    {W : Set (A × B)} (hW : MeasurableSet W) : Lp ℂ 2 (μ.prod ν) :=
  ((middleEndpointKernel_memLp hf hg).indicator hW.nullMeasurableSet).toLp
    (W.indicator (middleEndpointKernel ρ f g))

/-- Restrict the common-spectator pairing to the support of the coefficient.
The same formula can test individual annular basis elements. -/
theorem responseCalibration_middleFunctional_eq_supported {f : A × X → ℂ}
    {g : B × X → ℂ} (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ))
    {W : Set (A × B)} (hW : MeasurableSet W) {K : Lp ℂ 2 (μ.prod ν)}
    (hK : ∀ᵐ z ∂μ.prod ν, z ∉ W → K z = 0) :
    responseCalibration_middleFunctional hf hg K =
      ⟪responseCalibration_middleSupportedEndpoint hf hg hW, K⟫_ℂ := by
  simp only [responseCalibration_middleFunctional, innerSL_apply_apply,
    responseCalibration_middleSupportedEndpoint, L2.inner_def, RCLike.inner_apply']
  apply integral_congr_ae
  filter_upwards [hK, (middleEndpointKernel_memLp hf hg).coeFn_toLp,
    ((middleEndpointKernel_memLp hf hg).indicator hW.nullMeasurableSet).coeFn_toLp] with z hKz h0 h1
  by_cases hz : z ∈ W
  · rw [h0, h1, indicator_of_mem hz]
  · simp only [hKz hz, mul_zero]

/-- Expand the literal Cartesian pairing using a basis supported on the
active slots, once the restricted endpoint pairing lies in its subspace. -/
theorem responseCalibration_middleFunctional_hasSum_supported {T : Type*}
    {f : A × X → ℂ} {g : B × X → ℂ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ))
    {W : Set (A × B)} (hW : MeasurableSet W)
    {U : Submodule ℂ (Lp ℂ 2 (μ.prod ν))} [CompleteSpace U]
    (basis : HilbertBasis T ℂ U)
    (hU : responseCalibration_middleSupportedEndpoint hf hg hW ∈ U)
    (hBasis : ∀ i, ∀ᵐ z ∂μ.prod ν, z ∉ W → (basis i : Lp ℂ 2 (μ.prod ν)) z = 0)
    {K : Lp ℂ 2 (μ.prod ν)} (hK : ∀ᵐ z ∂μ.prod ν, z ∉ W → K z = 0) :
    HasSum (fun i =>
      ⟪(basis i : Lp ℂ 2 (μ.prod ν)), K⟫_ℂ *
        responseCalibration_middleFunctional hf hg (basis i))
      (responseCalibration_middleFunctional hf hg K) := by
  let F := innerSL ℂ (responseCalibration_middleSupportedEndpoint hf hg hW)
  have h := (F.comp U.subtypeL).hasSum (basis.hasSum_orthogonalProjectionOnto K)
  rw [responseCalibration_middleFunctional_eq_supported hf hg hW hK]
  have hProjection : F (U.orthogonalProjectionOnto K) =
      ⟪responseCalibration_middleSupportedEndpoint hf hg hW, K⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨_, hU⟩ K
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_smul,
    smul_eq_mul, hProjection] at h
  refine h.congr_fun fun i => ?_
  rw [responseCalibration_middleFunctional_eq_supported hf hg hW (hBasis i)]
  rfl

end QG.Scalar.Fields
