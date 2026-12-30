import QG.Scalar.Fields.Flight.Corrections.FlightFrameDiagonalMap
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSlope
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp

/-! The logarithm chosen from the coefficient agrees with the physical equator operator. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} {θ : Param} {D : ℝ}
    {A : amplitudeSpace →L[ℝ] amplitudeSpace}

theorem stationWaveLogSlice
    (h : FlightFrameSlice B θ D A)
    {I : Set (Param × ℝ)} (hI : IsOpen I)
    {p : Param × ℝ → Function3} (hp : FlightFrameCoefficient I p)
    (ht : (θ,0) ∈ I)
    (he : ∀ z : Space3, z ≠ 0 →
      p (θ,0) z = Real.log ((B.A θ).ψ (0,‖z‖)^4)) :
    A = pilotGrazingLogOp (p (θ,0)) := by
  obtain ⟨P, hP⟩ := flight_frame_diagonal_map
  obtain ⟨u, _, hRep⟩ := hp.uniform hI
  obtain ⟨_, _, hLam, d, hd, hPhysical, _, hKernel, _⟩ := h
  have hPhysicalKernel : FlightFrameKernel d (P (u (θ,0))) := by
    apply hP _ _ hd
    intro a z hz
    rw [(hRep (θ,0) ht).1 z, he z hz, ← hLam z hz]
    exact hPhysical a z
  have hEq : A = P (u (θ,0)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hKernel v, hPhysicalKernel v] with k hk hPhysicalAt
    exact hk.trans hPhysicalAt.symm
  apply (pilotGrazingLogOp_kernel hI hp ht).2 A
  rw [hEq]
  intro spectrum hSpectrum hInverse
  apply hP _ _ hSpectrum
  intro a z _
  rw [(hRep (θ,0) ht).1 z]
  exact hInverse a z

end QG.Scalar.Measurements.Stations
