import QG.Scalar.Fields.Flight.Columns.FlightFrameRateHessian
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlanePrincipal
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneScalar

/-! The inverse logarithmic normalization on the principal rate
and the mixed tensor-scalar block of the same spatial Hessian. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open private tt_scale plane_scaled_right from QG.Scalar.Fields.Flight.Corrections.FlightFramePlanePrincipal

def flightFramePlaneMode (c : Constants) (ψ : ℝ) (k : Space3) (Q P : Mat3) (u v : ℝ) :
    DensityRates :=
  flightFramePlaneFree c (fun i => k i) (ψ^2 • Q) ((‖k‖/ψ^2) • P) (u/ψ^2) (‖k‖*ψ^2*v)

private theorem plane_det {H : DensityValues} {ψ : ℝ} (hψ : 0 < ψ)
    (hH : H.metric = ψ^4 • (1 : Mat3)) : 0 < H.metric.det := by
  rw [hH, Matrix.det_smul, Matrix.det_one, mul_one]
  positivity

theorem flight_frame_plane_mode (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) (A : DensityRates)
    (k : Space3) {Q P R : Mat3} (hQ : FlightFrameTT (fun i => k i) Q)
    (hP : FlightFrameTT (fun i => k i) P) (hR : R.IsSymm) (S : Mat3)
    (u v r s : ℝ) (a : AuxiliarySlot → ℝ) :
    let D := flightFramePlaneMode c ψ k Q P u v
    let E := (flightFramePlaneMode c ψ k R S r s).shiftBy (flightFramePlaneAux (fun i => k i) a) 1
    fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H.coords,A.entry) (0,D.entry) (0,E.entry) =
      (1+H.lapseCorrection)/ψ^2 * ‖k‖^2 * (dot3 Q R + dot3 P S + u*r + v*s) +
      ‖k‖ * (∑ i, H.shift i * k i) * (dot3 Q S + dot3 P R + v*r + u*s) := by
  intro D E
  rw [flight_frame_rate_hessian c (plane_det hψ hH)]
  refine (flight_frame_plane_principal c H hψ hH (fun i => k i) (tt_scale hQ (ψ^2))
    (tt_scale hP (‖k‖/ψ^2)) (hR.smul (ψ^2)) ((‖k‖/ψ^2) • S)
    (u/ψ^2) (‖k‖*ψ^2*v) (r/ψ^2) (‖k‖*ψ^2*s) a).trans ?_
  simp only [dot3_scale,plane_scaled_right,← EuclideanSpace.real_norm_sq_eq k]
  field_simp [hψ.ne']
  ring

/-- In a tensor configuration direction the scalar row at the
next order vanishes even for nonzero background rates. -/
theorem flight_frame_plane_decouple (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) (A : DensityRates)
    (k : Space3) {Q : Mat3} (hQ : FlightFrameTT (fun i => k i) Q)
    (u v : ℝ) :
    let D : DensityRates := ⟨0,0,v,fun i => k i * u,0,0⟩
    let V : DensityValues := ⟨c.kappa • (ψ^2 • Q),0,0⟩
    fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H.coords,A.entry)
      (V.coords,0) (0,D.entry) = 0 := by
  intro D V
  have h := tt_scale (tt_scale hQ (ψ^2)) c.kappa
  exact (flight_frame_value_hessian c (plane_det hψ hH) A D V).unique
    (flight_frame_plane_scalar c H hψ hH _ h.1 h.2.1 h.2.2 A u v)

end QG.Scalar.Fields
