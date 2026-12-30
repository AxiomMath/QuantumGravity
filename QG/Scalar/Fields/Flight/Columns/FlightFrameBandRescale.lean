import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximation
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentGain
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowAlgebra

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

theorem FlightFrameBandMultiplier.rescale {A a : Space3 → ℂ} {n : ℕ}
    (h : FlightFrameBandMultiplier A (flightFrameWindow*a) n)
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {E : Type*} (K : Set E) (m : ℕ) :
    FlightFrameApproximation K m (fun _ l => (l:ℂ)^(2*n) • flightFrameMomentumOp A)
      (fun _ => flightFrameWindowOp (fun _ => a)) := by
  obtain ⟨C, hC, hMoment⟩ := h.moment m
  refine ⟨m+2*n, C, zero_le_one.trans hC, ?_⟩
  intro t ht l hl p hp hp' u R hu
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
  have hCancel : (l : ℂ)^(2*n) * ((l : ℂ)⁻¹)^(2*n) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hl₀.ne'), one_pow]
  let v := flightFrameMomentumOp (fun k => (flightFrameWindow*a) ((l^2)⁻¹ • k)) u
  have hError : ‖flightFrameMomentumOp A u - ((l : ℂ)⁻¹)^(2*n) • v‖ ≤
      C*R*(l⁻¹)^(m+2*n) := (hMoment hl p hp hp' hu).2
  change ‖((l : ℂ)^(2*n) • flightFrameMomentumOp A) u -
      flightFrameWindowOp (fun _ => a) l u‖ ≤ _
  rw [flight_frame_window_momentum ha, smul_apply]
  calc
    _ = ‖(l : ℂ)^(2*n) • (flightFrameMomentumOp A u - ((l : ℂ)⁻¹)^(2*n) • v)‖ := by
      rw [smul_sub, smul_smul, hCancel, one_smul]
    _ ≤ l^(2*n) * (C*R*(l⁻¹)^(m+2*n)) := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl₀.le]
      exact mul_le_mul_of_nonneg_left hError (pow_nonneg hl₀.le _)
    _ = (C*R*(l⁻¹)^m) * (l^(2*n) * (l⁻¹)^(2*n)) := by
      rw [pow_add]
      ring
    _ = C*R*(l⁻¹)^m := by
      rw [← mul_pow, mul_inv_cancel₀ hl₀.ne', one_pow, mul_one]

end QG.Scalar.Fields
