import QG.Scalar.Fields.Newton.Evolution.HighInactiveMotion

/-! Comparison with free flight at bounded moving dates in the cone branch. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical Radiation
open RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private high_inactive_events high_inactive_radius from QG.Scalar.Fields.Newton.Evolution.HighInactiveGraph
open private high_inactive_return from QG.Scalar.Fields.Newton.Evolution.HighInactiveMotion
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F)

include trial in
/-- The inactive cone comparison retains every inverse power on the broad
ball with one eventual threshold for all signed dates of magnitude at most `B`. -/
theorem orbit_cone_wait_uniform (hFlat : R₀.upper.fit.flat = S.fit.flat)
    (hW : R₀.d.windows = S.design.windows)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c S.design.windows L y) (h : BroadInputs (base c) L R D v)
    (B : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ T : ℝ, |T| ≤ B →
      let d := L n * xNorm 0 (y n)^2
      let u : (before c σ).H.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      L n^(99/100:ℝ)/4 ≤ d → d - ‖L n • flux (y n)‖ ≤ L n^(95/100:ℝ) →
      ‖pulseRadialWait F (L n * T) u - (before c σ).F.free (L n * T) u‖ ≤ (L n^k)⁻¹ * D n := by
  obtain ⟨K, hK, hFlight⟩ := high_inactive_flight R₀ (2*(k+2))
  filter_upwards [high_inactive_cut S trial hL hy hI h (k+1), h.1,
    hL.eventually high_inactive_radius, hL.eventually_gt_atTop 0,
    hL.eventually_ge_atTop (2 + 2*K*B)] with n cut hv radius hl hLarge
  intro T hTime d u hd hGap
  have hD := (norm_nonneg _).trans hv.2.2
  have hScale : 2 + 2*K*|T| ≤ L n :=
    (add_le_add (le_refl (2 : ℝ)) (mul_le_mul_of_nonneg_left hTime (by positivity : 0 ≤ 2*K))).trans hLarge
  obtain ⟨hd₀, hInv⟩ := radius d hd
  obtain ⟨z, hNear, hzN, hzA, hzB, hzW⟩ := cut hd hGap
  rw [← hW] at hzW
  have hWait := hFlight d hd₀ z (high_inactive_events S R₀ hFlat hzA) hzB hzW (L n * T)
  apply high_inactive_return (pulseRadialWait F (L n * T))
    (lowerClock_freeUnitary (before c σ) (L n * T)) hl hScale hD hNear
  exact hWait.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hInv (k+2)) (by positivity))
    hzN (norm_nonneg _) (by positivity))

include trial in
/-- Along an eventually bounded sequence of signed wait dates, the inactive
cone comparison retains every inverse power on the broad ball. -/
theorem orbit_cone_wait (hFlat : R₀.upper.fit.flat = S.fit.flat)
    (hW : R₀.d.windows = S.design.windows)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c S.design.windows L y) (h : BroadInputs (base c) L R D v)
    (T : ℕ → ℝ) (hT : ∃ B : ℝ, ∀ᶠ n in atTop, |T n| ≤ B) (k : ℕ) :
    ∀ᶠ n in atTop, let d := L n * xNorm 0 (y n)^2
      let u : (before c σ).H.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      L n^(99/100:ℝ)/4 ≤ d → d - ‖L n • flux (y n)‖ ≤ L n^(95/100:ℝ) →
      ‖pulseRadialWait F (L n * T n) u - (before c σ).F.free (L n * T n) u‖ ≤ (L n^k)⁻¹ * D n := by
  obtain ⟨B, hB⟩ := hT
  filter_upwards [orbit_cone_wait_uniform S trial R₀ hFlat hW hL hy hI h B k,
    hB] with n hWait hTime
  exact hWait (T n) hTime

end QG.Scalar.Dynamics.Einstein
