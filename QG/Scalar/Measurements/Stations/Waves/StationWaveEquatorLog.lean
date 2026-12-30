import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp
import QG.Scalar.Measurements.Stations.Waves.StationWaveSliceUnique

/-! The logarithm chosen from the original equator coefficient is the slice operator. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry Filter MeasureTheory
open scoped ComplexConjugate Convolution

open private frame_inverse_cis from QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRadial
open private cis_integral_injective from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

set_option autoImplicit false

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem stationWaveEquatorLog {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ}
    {center θ : Param} {B : SeedBox e hχ b τ center} {D : ℝ} {A : FrameOp}
    (h : FlightFrameSlice B θ D A) :
    A = pilotGrazingLogOp
      (fun y => Real.log (1 + (e.lift (energyData c (B.z θ))).1.1 y)) := by
  let p : Function3 := fun y => Real.log (1 + (e.lift (energyData c (B.z θ))).1.1 y)
  change A = pilotGrazingLogOp p
  obtain ⟨_, _, _, d, hd, hPhysical, _, hKernel, _⟩ := h
  change (∀ a y, radialAngularInverse (d a) y = ((flightFrameScale a * p y : ℝ) : ℂ))
    at hPhysical
  have hLog : FlightFrameLogKernel p A := by
    intro d' hd' hPhysical'
    have hFactor : (radialAngularFactor : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      unfold radialAngularFactor
      positivity
    have hDensity (a : Component) : d a =ᵐ[volume] d' a := by
      apply cis_integral_injective (hd a).2 (hd' a).2
      intro y
      have hInverse := (hPhysical a y).trans (hPhysical' a y).symm
      rw [frame_inverse_cis, frame_inverse_cis] at hInverse
      exact mul_left_cancel₀ hFactor hInverse
    intro u
    filter_upwards [hKernel u] with k hk
    rw [hk]
    apply congrArg (radialMeshFibreProjection k)
    funext a
    simp only [radialAngularProductSpectrum, convolution_congr _ (hDensity a) EventuallyEq.rfl]
  have hChosen : FlightFrameLogKernel p (pilotGrazingLogOp p) :=
    Classical.epsilon_spec ⟨A, hLog⟩
  have hChosenKernel := hChosen d hd hPhysical
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [hKernel u, hChosenKernel u] with k hk hk'
  exact hk.trans hk'.symm

end QG.Scalar.Measurements.Stations
