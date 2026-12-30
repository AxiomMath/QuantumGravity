import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLabels
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! Signed free flight preserves broad entry data and its laboratory representative. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open Canonical.RadialDelay (Windows legEnergy)
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private flight_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The free phase preserves every weighted norm and every restricted energy norm. -/
theorem BroadEntry.flight {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadEntry c L b x) (T : ℝ) :
    BroadEntry c L b (fun n => freeFlight T (x n)) := by
  have hWeight (m n : ℕ) :
      weightAmp (labelWeight m) (freeFlight T (x n)) =
        freeFlight T (weightAmp (labelWeight m) (x n)) :=
    softBall_weight_flight (labelWeight m) T (x n)
  obtain ⟨K, hK, hInterval⟩ := h.intervals
  refine ⟨⟨fun n => freeFlight_valid T (h.input.valid n), ?_, ?_⟩, ⟨K, hK, ?_⟩⟩
  · intro n m
    rw [hWeight]
    exact freeFlight_valid T (h.input.weighted n m)
  · intro m
    obtain ⟨D, hD, hPrice⟩ := h.input.size m
    refine ⟨D, hD, hPrice.mono fun n hn => ?_⟩
    rwa [hWeight, normAmp_flight]
  · filter_upwards [hInterval] with n hn lo hi h₀ h₁ h₂ h₃
    rw [toEnergy_flight, ← flight_indicator, normAmp_flight]
    exact hn lo hi h₀ h₁ h₂ h₃

theorem broad_frame_flight (c : Constants) (L : ℕ → ℝ) (x : ℕ → Amp) (T : ℝ) (n : ℕ) :
    broadFrameLabel c L (fun n => freeFlight T (x n)) n =
      freeFlight T (broadFrameLabel c L x n) := by
  funext k i
  simp only [broadFrameLabel, toAmp, toEnergy, weightedAmp, freeFlight, Pi.smul_apply,
    Complex.real_smul]
  ring

/-- The squared first energy norm obeys the same stage-weighted smallness criterion
as the opening strength. -/
theorem BroadEntry.soft {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadEntry c L b x) (W : Windows) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0))
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n => xNorm 1 (toEnergy c (x n))^2 * (1 + (W.stage ((L n)^5) : ℝ)))
      atTop (𝓝 0) := by
  have hbAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hb.abs
  obtain ⟨A, _, hPrice⟩ := (h.input.labels hL hbAbs).2.2
  have hUpper : Tendsto (fun n => A^2 * ((b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul (A^2)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hUpper
  filter_upwards [hPrice] with n hn
  calc
    _ ≤ (A * |b n|)^2 * (1 + (W.stage ((L n)^5) : ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2) (by positivity)
    _ = _ := by rw [mul_pow, sq_abs, mul_assoc]

end QG.Scalar.Dynamics.Radiation
