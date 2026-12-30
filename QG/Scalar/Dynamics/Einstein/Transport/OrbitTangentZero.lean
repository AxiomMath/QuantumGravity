import QG.Scalar.Geometry.Flow.TangentStability
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight
import QG.Scalar.Laboratory.NewtonTensorFlow

/-! Identification of the vacuum tangent on a signed time interval. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Canonical.BH.RegularFlow Geometry.Dirichlet
open private vacuum_flow_ae from QG.Scalar.Laboratory.NewtonTensorFlow
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

set_option autoImplicit false

/-- The tangent of the matched Einstein flow at vacuum is signed free flight. -/
theorem orbit_tangent_zero {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {F : Geometry.EinsteinFlow c} (he : e.flow = F.flow) {K T : ℝ}
    (h : F.TangentInterval K 0 T) {v : Amp} (hv : SmoothEnergy v)
    {t : ℝ} (ht : |t| ≤ T) :
    F.tangent 0 v t =ᵐ[volume] freeFlight t v := by
  have hFree : F.gradient.Tangent (fun _ => 0) (fun s => freeFlight s v) T := by
    intro s _
    have hSmooth : SmoothEnergy (freeFlight s v) := fun m => freeFlight_X s (hv m)
    refine ⟨hSmooth, fun m => ?_⟩
    have hLin := F.gradient.linearization_zero (freeFlight s v) (hSmooth 2)
    have hVelocity :
        vectorField (freeFlight s v) =ᵐ[volume]
          vectorField (F.gradient.linearization 0 (freeFlight s v)) :=
      hLin.symm.mono fun k hk =>
        congrArg (fun a : Component → ℂ => fun i => -Complex.I * ‖k‖ * a i) hk
    exact (QG.Scalar.Laboratory.newton_free_flight_hasDerivAt hv m s).congr_deriv
      (tangent_coordinates_congr m hVelocity)
  have hFreeFlow : F.gradient.Tangent (F.flow 0) (fun s => freeFlight s v) T := by
    refine F.gradient.tangent_base_congr hFree fun s _ => ?_
    rw [← he]
    exact (vacuum_flow_ae e s).symm
  have hInit : F.tangent 0 v 0 =ᵐ[volume] freeFlight 0 v := by
    simpa only [freeFlight_zero] using h.initial v hv
  exact h.unique le_rfl (h.equation v hv) hFreeFlow hInit t ht

end QG.Scalar.Dynamics.Einstein
