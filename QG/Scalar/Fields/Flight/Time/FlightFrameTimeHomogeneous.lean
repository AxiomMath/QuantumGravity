import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMoment
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Simultaneous real scaling of both columns of the physical moment. -/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Canonical.Null

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} (e : Canonical.Background x)

private theorem timeMetric_scale (z w : Label) (r : ℝ) (p : Four) :
    flightFrameTimeMetric e z (r • w) p = r • flightFrameTimeMetric e z w p := by
  let f := fun a : ℝ => metricPath c e.lift (e.flow (energyData c (z + a • w))) p
  have h := deriv_comp_mul_left r f 0
  rw [mul_zero] at h
  simp only [f,flightFrameTimeMetric,smul_smul,mul_comm r] at h ⊢
  exact h

private theorem timeField_scale (z w : Label) (r : ℝ) (p : QuotientPoint)
    (i : Axis) (x : Space3) :
    flightFrameTimeField e z (r • w) p i x = r * flightFrameTimeField e z w p i x := by
  let M := flightFrameTimeMetric e z w
  have h (j k : Index) : (fun v => flightFrameTimeMetric e z (r • w) v j k) =
      r • (fun v => M v j k) := by
    funext v
    rw [timeMetric_scale]
    rfl
  have hD (j k : Index) (v d : Four) :
      fderiv ℝ (fun q => flightFrameTimeMetric e z (r • w) q j k) v d =
        r * fderiv ℝ (fun q => M q j k) v d := by
    rw [h,fderiv_const_smul_field]
    rfl
  unfold flightFrameTimeField flightFrameTimeVector
  simp only [hD]
  simp only [timeMetric_scale,Matrix.smul_apply,smul_eq_mul,M,mul_assoc,← Finset.mul_sum]
  ring

theorem flight_frame_time_homogeneous (z : Label) (Q : QuotientPoint → QuotientPoint)
    (T : ℝ) (ψ : ℝ → ℝ) (k : ℤ) (w u : Label) (r : ℝ) (i : Axis) (a : Space3) (s : ℝ) :
    flightFrameTimeMoment e z Q T ψ k (s • w) (s • u) r i a =
      (s:ℂ) * flightFrameTimeMoment e z Q T ψ k w u r i a := by
  unfold flightFrameTimeMoment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [flightFrameTimeMix,flightFrameTimeRay,timeField_scale,Complex.ofReal_mul]
  ring

end QG.Scalar.Fields
