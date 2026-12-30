import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadImpulseInput
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice

/-! The broad scale gives a first-order weighted bound from a quadratic jet. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein

set_option autoImplicit false

/-- The squared eighth-root scale times the signal is bounded by the
square root of the original quadratic rate. -/
theorem broad_jet_rate {S b : ℕ → ℝ} (hS : ∀ n, 1 ≤ S n)
    (hb : Tendsto (fun n => (b n)^2 * S n) atTop (𝓝 0)) :
    Tendsto (fun n => ((S n)^(1/8 : ℝ))^2 * |b n|) atTop (𝓝 0) := by
  have hRoot : Tendsto (fun n => Real.sqrt ((b n)^2 * S n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hb
  refine squeeze_zero (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun n => ?_) hRoot
  have hSn : 0 ≤ S n := zero_le_one.trans (hS n)
  rw [← Real.rpow_mul_natCast hSn, Real.sqrt_mul (sq_nonneg (b n)),
    Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, mul_comm (|b n|)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (hS n) (by norm_num)) (abs_nonneg _)

/-- Adding back the quadratic coefficient bounds the error after the linear term. -/
theorem broad_jet_first {G b : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp}
    (hG : ∀ n, 1 ≤ G n) (hb : Tendsto (fun n => (G n)^2 * |b n|) atTop (𝓝 0))
    (hv : MiddleInput G v)
    (h : MiddleInput (fun n => (b n)^2 * ((G n)^2 * |b n|))
      (fun n => x n - (b n • u + (b n)^2 • v n))) :
    MiddleInput (fun n => G n * (b n)^2) (fun n => x n - b n • u) := by
  have hRemainder : MiddleInput (fun n => G n * (b n)^2)
      (fun n => x n - (b n • u + (b n)^2 • v n)) := by
    apply broad_input_mono h
    filter_upwards [hb.eventually_le_const zero_lt_one] with n hn
    calc
      _ ≤ (b n)^2 * G n := mul_le_mul_of_nonneg_left (hn.trans (hG n)) (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hQuadratic : MiddleInput (fun n => G n * (b n)^2) (fun n => (b n)^2 • v n) := by
    apply broad_input_mono (broad_input_smul hv (fun n => (b n)^2))
    exact Eventually.of_forall fun n => by
      rw [abs_of_nonneg (sq_nonneg (b n)), mul_comm]
  simpa only [sub_add_eq_sub_sub, sub_add_cancel] using broad_input_add hRemainder hQuadratic

end QG.Scalar.Dynamics.Radiation
