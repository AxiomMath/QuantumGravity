import QG.Scalar.Dynamics.Radiation.Shares.BroadHighSteps
import QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalEndpoint

/-! The quadratic closing endpoint allows the square-root stage weight
in the radial time estimates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral

set_option autoImplicit false

theorem FittedReturn.low_square {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {W : Canonical.RadialDelay.Windows} {L b : ℕ → ℝ} {u : ℕ → Amp} {d : History} {r : Amp}
    (hFit : FittedReturn e d b (fun n => toEnergy c (u n))) (hr : Canonical.ReturnWave e d r)
    (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * Real.sqrt (1 + (W.stage ((L n)^5) : ℝ)))
      atTop (𝓝 0)) :
    BroadLowClock c W L u := by
  unfold BroadLowClock
  have hb : Tendsto b atTop (𝓝 0) := hs.2.mono_right nhdsWithin_le_nhds
  obtain ⟨C, _, hSize⟩ := hFit.closing_size hr hb 1
  have hRate : Tendsto (fun n =>
      C^2 * ((b n)^2 * Real.sqrt (1 + (W.stage ((L n)^5) : ℝ)))^2)
      atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (hsmall.pow 2).const_mul (C^2)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hRate
  filter_upwards [hSize] with n hSize
  let s : ℝ := 1 + (W.stage ((L n)^5) : ℝ)
  have hs₀ : 0 ≤ s := add_nonneg zero_le_one (Nat.cast_nonneg _)
  change xNorm 1 (toEnergy c (u n))^2 * s ≤ C^2 * ((b n)^2 * Real.sqrt s)^2
  calc
    _ ≤ (C * (b n)^2)^2 * s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSize 2) hs₀
    _ = C^2 * ((b n)^2 * Real.sqrt s)^2 := by
      rw [mul_pow C, mul_pow ((b n)^2), Real.sq_sqrt hs₀, mul_assoc]

end QG.Scalar.Dynamics.Radiation
