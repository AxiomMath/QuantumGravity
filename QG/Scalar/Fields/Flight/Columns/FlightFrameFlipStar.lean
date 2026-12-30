import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip
import QG.Scalar.Fields.Flight.Columns.FlightFrameOpAdjoint

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

open scoped InnerProductSpace
open QG.Scalar.Geometry.Dirichlet

theorem flight_frame_J_inner (u v : FourierLp) :
    ⟪flightFrameJ u,flightFrameJ v⟫_ℂ = conj ⟪u,v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  calc
    _ = ∫ k : Space3, conj (conj (u (-k)) * v (-k)) := by
      apply integral_congr_ae
      filter_upwards [flight_frame_J.1.1 u, flight_frame_J.1.1 v] with k hu hv
      simp only [RCLike.inner_apply', hu, hv, map_mul, starRingEnd_self_apply]
    _ = _ := by
      simpa only [RCLike.inner_apply'] using
        integral_neg_eq_self (fun k : Space3 => conj (conj (u k) * v k)) volume


theorem flight_frame_flip_star (A : Op) :
    flightFrameFlip (star A) = star (flightFrameFlip A) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint A, ContinuousLinearMap.star_eq_adjoint (flightFrameFlip A),
    ContinuousLinearMap.adjoint_inner_left, flight_frame_flip_apply, flight_frame_flip_apply]
  calc
    _ = conj ⟪ContinuousLinearMap.adjoint A (flightFrameJ u), flightFrameJ v⟫_ℂ := by
      simpa only [flight_frame_J.1.2.2.1] using
        flight_frame_J_inner (ContinuousLinearMap.adjoint A (flightFrameJ u)) (flightFrameJ v)
    _ = conj ⟪flightFrameJ u, A (flightFrameJ v)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by
      simpa only [flight_frame_J.1.2.2.1] using
        (flight_frame_J_inner (flightFrameJ u) (A (flightFrameJ v))).symm


theorem flight_frame_flip_mul (A B : Op) :
    flightFrameFlip (A * B) = flightFrameFlip A * flightFrameFlip B := by
  apply ContinuousLinearMap.ext
  intro u
  change flightFrameJ (A (B (flightFrameJ u))) =
    flightFrameJ (A (flightFrameJ (flightFrameJ (B (flightFrameJ u)))))
  rw [flight_frame_J.1.2.2.1]


theorem flight_frame_real_position {p : Function3}
    (h : Measurable p) {M : ℝ} (hM : ∀ x, ‖p x‖ ≤ M) :
    let A := flightFramePositionOp (fun x => (p x:ℂ))
    star A = A ∧ flightFrameFlip A = A := by
  intro A
  have hp : Measurable (fun x => (p x : ℂ)) := Complex.continuous_ofReal.measurable.comp h
  have hb (x : Space3) : ‖(p x : ℂ)‖ ≤ M := by simpa only [Complex.norm_real] using hM x
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simpa only [A, Complex.conj_ofReal] using flight_frame_position_adjoint hp hb v u
  · apply ContinuousLinearMap.ext
    intro u
    rw [flight_frame_flip_apply]
    simpa only [A, Complex.conj_ofReal, flight_frame_J.1.2.2.1] using
      flight_frame_position_mate hp hb flight_frame_J.1.2.1 (flightFrameJ u)

end QG.Scalar.Fields
