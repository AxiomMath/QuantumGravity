import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionSpectrum
import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps
import QG.Scalar.Fields.Flight.Columns.FlightFrameOffsetProduct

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

variable {l : ℝ} {p : Space3} {m n : ℕ} {u v : FourierLp} {B C : ℝ}

open scoped FourierTransform

theorem FlightFrameMoment.position (h : FlightFrameMoment l p m u B)
    (hl : 1 ≤ l) {f d : Space3 → ℂ} (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C)
    (hd : Measurable d) (hi : Integrable d) (he : ∀ x, radialAngularInverse d x = f x)
    (hw : Integrable (fun q : Space3 => (1+‖q‖)^m * ‖d q‖)) :
    FlightFrameMoment l p m (flightFramePositionOp f u)
      (‖radialAngularFactor‖ * lpNorm (fun q => (1+‖q‖)^m * ‖d q‖) 1 volume * B) := by
  have hPhysical (w : FourierLp) : ∀ᵐ x ∂volume,
      (𝓕⁻ (flightFramePositionOp f w)) x =
        (0 + radialAngularInverse d ((2 * Real.pi) • x)) * (𝓕⁻ w) x := by
    filter_upwards [(flight_frame_position_op hf hC).2 w] with x hx
    simpa only [zero_add, he] using hx
  have hRep : ⇑(flightFramePositionOp f u) =ᵐ[volume] radialAngularProductSpectrum d (⇑u) := by
    exact (flight_frame_position_spectrum (c := 0) hd hi hPhysical u).mono fun k hk => by
      simpa only [flightFrameSpatialProduct, zero_mul, zero_add] using hk
  obtain ⟨_, hMem, hBound⟩ :=
    flight_frame_offset_product hl p (Lp.stronglyMeasurable u).measurable hd m hw h.1
  refine (FlightFrameMoment.coe_iff hRep).2 ⟨hMem, hBound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left h.2 (mul_nonneg (norm_nonneg _) lpNorm_nonneg)

end QG.Scalar.Fields
