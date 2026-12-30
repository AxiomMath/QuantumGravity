import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBalance

/-! Absolute integration and order of summation in the variable-width
resolution of the observed time moment. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

def flightFrameTimePacket (f : Space3 → ℂ) (ξ : Space3) : ℂ :=
  ∫ k, (flightFrameTimeMass k 1 ξ : ℂ) * f k

private theorem time_packet_meas : Measurable (fun z : Space3 × Space3 =>
    (flightFrameTimeMass z.2 1 z.1 : ℂ)) := by
  unfold flightFrameTimeMass flightFrameTimeBell flightFrameTimeScale
    flightFrameTimeGrad flightFrameTimeWidth
  fun_prop

theorem flight_frame_time_packet :
    ∃ C ≥ (0:ℝ), ∀ {f : Space3 → ℂ}, AEStronglyMeasurable f volume →
    Integrable (fun k => (1+‖k‖)^10 * ‖f k‖) →
    Integrable (flightFrameTimePacket f) ∧
    (∫ ξ, flightFrameTimePacket f ξ) = (flightFrameTimeVolume : ℂ) * ∫ k, f k ∧
    ∀ ξ, ‖flightFrameTimePacket f ξ‖ ≤
      C * (∫ k, (1+‖k‖)^10 * ‖f k‖) / (1+‖ξ‖)^4 := by
  obtain ⟨C,hC,dom⟩ := flight_frame_time_dominated
  have mass := flight_frame_time_balance.2
  have bound (k ξ : Space3) := (dom k 1 (right_mem_Icc.mpr zero_le_one) ξ).1
  refine ⟨C,hC,?_⟩
  intro f hf hi
  let F := fun ξ k => (flightFrameTimeMass k 1 ξ : ℂ) * f k
  let L := fun k => (1+‖k‖)^10 * ‖f k‖
  have hL (ξ k) : ‖F ξ k‖ ≤ ((1+‖ξ‖)^4)⁻¹ * (C * L k) := by
    unfold F L
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (bound k ξ) (norm_nonneg _)).trans_eq (by ring)
  have hProd : Integrable (Function.uncurry F) (volume.prod volume) :=
    (flight_frame_time_weight.mul_prod (hi.const_mul C)).mono'
      (time_packet_meas.aestronglyMeasurable.mul
        (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      (.of_forall fun z => hL z.1 z.2)
  refine ⟨hProd.integral_prod_left,?_,?_⟩
  · change (∫ ξ, ∫ k, F ξ k) = _
    rw [integral_integral_swap hProd,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    unfold F
    rw [integral_mul_const,integral_complex_ofReal,mass]
  intro ξ
  change ‖∫ k, F ξ k‖ ≤ _
  refine (norm_integral_le_of_norm_le
    ((hi.const_mul C).const_mul (((1+‖ξ‖)^4)⁻¹)) (.of_forall (hL ξ))).trans_eq ?_
  rw [integral_const_mul,integral_const_mul]
  ring

end QG.Scalar.Fields
