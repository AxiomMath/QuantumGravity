import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRadial

/-! The actual slice fixes the leading operator independently of the kernel bound. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry Filter MeasureTheory
open scoped ComplexConjugate Convolution

set_option autoImplicit false

open private frame_inverse_cis from QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRadial
open private cis_integral_injective from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-- Two leading frame operators on the same physical slice agree. -/
theorem stationWaveSlice_unique {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} {θ : Param} {D E : ℝ}
    {A Y : amplitudeSpace →L[ℝ] amplitudeSpace}
    (h : FlightFrameSlice B θ D A) (h' : FlightFrameSlice B θ E Y) : A = Y := by
  obtain ⟨_, _, _, d, hd, hdPhysical, _, hKernel, _⟩ := h
  obtain ⟨_, _, _, d', hd', hdPhysical', _, hKernel', _⟩ := h'
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold radialAngularFactor
    positivity
  have hDensity (a : Component) : d a =ᵐ[volume] d' a := by
    apply cis_integral_injective (hd a).2 (hd' a).2
    intro z
    have he := (hdPhysical a z).trans (hdPhysical' a z).symm
    rw [frame_inverse_cis, frame_inverse_cis] at he
    exact mul_left_cancel₀ hFactor he
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [hKernel u, hKernel' u] with k hk hk'
  rw [hk, hk']
  apply congrArg (radialMeshFibreProjection k)
  funext a
  simp only [radialAngularProductSpectrum, convolution_congr _ (hDensity a) EventuallyEq.rfl]

end QG.Scalar.Measurements.Stations
