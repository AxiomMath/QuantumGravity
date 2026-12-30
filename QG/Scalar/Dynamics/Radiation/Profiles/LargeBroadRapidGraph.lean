import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence
import QG.Scalar.Scattering.RadialRegistration
import QG.Spectral.Core

/-! Promotion of a rapidly small difference to each fixed incident graph. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- A difference that decays rapidly in norm satisfies the same incident
radius bounds with an arbitrarily reduced size at every fixed graph order. -/
theorem BroadInputs.rapid_sub {c : Constants} {L R D : ℕ → ℝ}
    {v u : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop)
    (hv : BroadInputs (base c) L R D v) (hu : BroadInputs (base c) L R D u)
    (h : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v n - u n‖ ≤ L n^(-p) * D n)
    (p : ℝ) (hp : 0 < p) :
    BroadInputs (base c) L R (fun n => L n^(-p) * D n) (fun n => v n - u n) := by
  let E := (base c).F.energy
  have hE : E.nonnegative := (freeOrbit (base c).F c.quantum).positive
  constructor
  · filter_upwards [hv.1, h p hp] with n hRange hSmall
    exact ⟨hRange.1, hRange.2.1, hSmall⟩
  · intro m
    filter_upwards [hv.1, hL.eventually_ge_atTop 1,
      h (2 * p) (mul_pos (by norm_num) hp), hv.2 (2*m), hu.2 (2*m)]
      with n hRange hLn hSmall hvHigh huHigh
    have hL₀ : 0 ≤ L n := zero_le_one.trans hLn
    have hD : 0 ≤ D n := (norm_nonneg (v n)).trans hRange.2.2
    have hR : 0 ≤ R n := zero_le_one.trans hRange.1
    obtain ⟨a, ha, haNorm⟩ := hvHigh
    obtain ⟨b, hb, hbNorm⟩ := huHigh
    have hHigh : ‖a - b‖ ≤ 4 * D n * R n^(2*m) :=
      (norm_sub_le _ _).trans ((add_le_add haNorm hbNorm).trans_eq (by ring))
    have hZero : Graph (E.power 0) (v n - u n) (v n - u n) :=
      (powerZero E _ _).mpr rfl
    obtain ⟨z, hz, hzNorm⟩ :=
      powerMidpoint hE (Nat.cast_nonneg (2*m)) hZero (graphSub ha hb)
    rw [show (0 + ((2*m : ℕ) : ℝ))/2 = (m : ℝ) by push_cast; ring] at hz
    refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    have hDecaySq : (L n)^(-(2 * p)) = ((L n)^(-p))^2 := by
      rw [← Real.rpow_mul_natCast hL₀]
      congr 1
      push_cast
      ring
    calc
      ‖z‖^2 ≤ ‖v n - u n‖ * ‖a - b‖ := hzNorm
      _ ≤ ((L n)^(-(2 * p)) * D n) * (4 * D n * R n^(2*m)) :=
        mul_le_mul hSmall hHigh (norm_nonneg _) (by positivity)
      _ = (2 * ((L n)^(-p) * D n) * R n^m)^2 := by
        rw [hDecaySq, mul_comm 2 m, pow_mul]
        ring

end QG.Scalar.Dynamics.Radiation
