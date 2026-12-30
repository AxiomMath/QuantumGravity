import QG.Scalar.Dynamics.Einstein.Fluctuations.KickCentre
import QG.Scalar.Dynamics.Einstein.Fluctuations.DriftWeight

/-! Small incident labels give small fitted kick centers at moving strengths. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false

/-- The fitted kick center tends to zero in every fixed label weight when the incident label does. -/
theorem ScaleLabel.kick_small {c : Constants} {L : ℕ → ℝ} {f : ℕ → Amp}
    (hf : ScaleLabel L f) (hL : Tendsto L atTop atTop)
    (hSmall : ∀ j, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (f n))) atTop (𝓝 0))
    (A : Shear c) :
    ∀ j, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (scaleKickCentre A (L n) (f n))))
      atTop (𝓝 0) := by
  intro j
  obtain ⟨K, _, hDrift⟩ := kick_drift_weight A j
  have hUpper : Tendsto (fun n => normAmp (weightAmp (labelWeight j) (f n)) +
      K * normAmp (weightAmp (labelWeight (j+2)) (f n))^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      (hSmall j).add ((tendsto_const_nhds (x := K)).mul ((hSmall (j+2)).pow 2))
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
  filter_upwards [hf.valid, hL.eventually_ge_atTop 1] with n hn hLn
  have hl : 0 < L n := zero_lt_one.trans_le hLn
  let d := responseLargeKickCenterLabel A hl (f n) - f n
  obtain ⟨_, hdWeight, hdNorm⟩ := hDrift hl hn.1 (hn.2 (j+2))
  have hCenter : scaleKickCentre A (L n) (f n) = f n + d := by
    rw [scaleKickCentre, dite_eq_left hl]
    dsimp only [d]
    rw [add_comm, sub_add_cancel]
  rw [hCenter, weighted_amp_add]
  exact (normAmp_add_bound (hn.2 j) hdWeight).trans (add_le_add le_rfl hdNorm)

end QG.Scalar.Fields
