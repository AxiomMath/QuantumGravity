import QG.Scalar.Laboratory.Newton.Flow.NewtonInversePath
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowDuality
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowTest
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput

/-! Uniform inverse-frequency control and low-ball gradient bounds
on the signed unit-strength trajectories. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Scalar.Laboratory
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X x_sub)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The incident zeroth label and the order-two gradient bound control
the inverse-frequency norm throughout the common signed interval. -/
theorem orbit_unit_inverse (c : Constants) {T : ℝ} (hT : 0 ≤ T)
    {x : ℕ → Amp} (hx : MiddleInput (fun _ => 1) x)
    {grad : ℕ → Amp → Amp} {y : ℕ → ℝ → Amp}
    (hSolve : ∀ᶠ n in atTop, solves 2 (grad n) (toEnergy c (x n)) (y n) T)
    (hGrad : ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T →
      X 2 (grad n (y n s)) ∧ xNorm 2 (grad n (y n s)) ≤ C) :
    ∃ I ≥ (1 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T →
      Amplitude (weightAmp newtonInverseFrequency (y n s)) ∧
        normAmp (weightAmp newtonInverseFrequency (y n s)) ≤ I := by
  obtain ⟨D, _, hLabels⟩ := hx.size 0
  obtain ⟨C, hC, hGrad⟩ := hGrad
  let R := Real.sqrt c.hbar * D
  refine ⟨max 1 (R + C*T), le_max_left _ _, ?_⟩
  filter_upwards [hSolve, hGrad, hLabels] with n hSolved hGn hLabel
  have hX := (newton_energy_label c 2 (hx.valid n) (hx.weighted n 3)).1
  have hInitial := newton_inverse_frequency c (hx.valid n) (hx.weighted n 0)
  have hInitialBound : normAmp (weightAmp newtonInverseFrequency (toEnergy c (x n))) ≤ R :=
    hInitial.2.trans (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hLabel)
      (Real.sqrt_nonneg _))
  have hPhysical (s : ℝ) (hs : |s| ≤ T) :
      X 2 (grad n (y n s)) ∧ normAmp (grad n (y n s)) ≤ C :=
    ⟨(hGn s hs).1, (amplitude_norm_of_X (hGn s hs).1).2.trans (hGn s hs).2⟩
  intro s hs
  obtain ⟨hAmp, hBound⟩ := newton_inverse_path hSolved hT hC hX hInitial.1 hInitialBound hPhysical s hs
  exact ⟨hAmp, hBound.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hC)).trans
    (le_max_right _ _))⟩

/-- The nonlinear low-frequency bound extends to the full gradient
using the inverse-frequency bound on the state. -/
theorem orbit_unit_gradient {c : Constants} {T : ℝ}
    {x : ℕ → Amp} {grad : ℕ → Amp → Amp} {y : ℕ → ℝ → Amp}
    (hSolve : ∀ᶠ n in atTop, solves 2 (grad n) (toEnergy c (x n)) (y n) T)
    (hGrad : ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T →
      X 2 (grad n (y n s)) ∧ xNorm 2 (grad n (y n s)) ≤ C)
    (hInverse : ∃ I ≥ (1 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T →
      Amplitude (weightAmp newtonInverseFrequency (y n s)) ∧
        normAmp (weightAmp newtonInverseFrequency (y n s)) ≤ I)
    (hNonlinear : ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → ∀ u ∈ Ioc (0 : ℝ) 1,
      normAmp ((Metric.ball (0 : Space3) u).indicator (grad n (y n s) - y n s)) ≤
        D * Real.sqrt u) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T →
      X 2 (grad n (y n s)) ∧ xNorm 2 (grad n (y n s)) ≤ B ∧
        ∀ u ∈ Ioc (0 : ℝ) 1,
          normAmp ((Metric.ball (0 : Space3) u).indicator (grad n (y n s))) ≤ B * Real.sqrt u := by
  obtain ⟨C, hC, hGrad⟩ := hGrad
  obtain ⟨I, hI, hInverse⟩ := hInverse
  obtain ⟨D, _, hNonlinear⟩ := hNonlinear
  let B := max C (D + 2*I)
  have hI₀ : 0 ≤ I := zero_le_one.trans hI
  refine ⟨B, hC.trans (le_max_left _ _), ?_⟩
  filter_upwards [hSolve, hGrad, hInverse, hNonlinear] with n hSolved hGn hIn hNn
  intro s hs
  let Y := y n s
  let G := grad n Y
  obtain ⟨hGX, hGSize⟩ := hGn s hs
  have hYX : X 2 Y := (hSolved.2 s (abs_le.mp hs)).2.1 2
  obtain ⟨hYW, hYSize⟩ := hIn s hs
  refine ⟨hGX, hGSize.trans (le_max_left _ _), ?_⟩
  intro u hu
  let U := Metric.ball (0 : Space3) u
  have hYLow : normAmp (U.indicator Y) ≤ 2*I*u := by
    apply newton_low_duality hYX (mul_nonneg (mul_nonneg (by norm_num) hI₀) hu.1.le)
    intro v hv hOff
    exact (newton_inverse_low hYX hYW hu.1 hv hOff).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hYSize (by norm_num)) hu.1.le) (Real.sqrt_nonneg _))
  have huRoot : u ≤ Real.sqrt u := Real.le_sqrt_of_sq_le
    (by nlinarith only [mul_nonneg hu.1.le (sub_nonneg.mpr hu.2)])
  have hYLowAmp := newton_indicator_amp (V := U) measurableSet_ball (amplitude_norm_of_X hYX).1
  have hNLowAmp := newton_indicator_amp (V := U) measurableSet_ball
    (amplitude_norm_of_X (x_sub hGX hYX)).1
  have hSplit : U.indicator G = U.indicator (G - Y) + U.indicator Y := by
    funext k
    by_cases hk : k ∈ U <;> simp [hk]
  change normAmp (U.indicator G) ≤ B * Real.sqrt u
  rw [hSplit]
  calc
    normAmp (U.indicator (G - Y) + U.indicator Y) ≤
        normAmp (U.indicator (G - Y)) + normAmp (U.indicator Y) := by
      rw [← ampLp_norm (amplitude_add hNLowAmp hYLowAmp), ampLp_add hNLowAmp hYLowAmp,
        ← ampLp_norm hNLowAmp, ← ampLp_norm hYLowAmp]
      exact norm_add_le _ _
    _ ≤ D * Real.sqrt u + 2*I * Real.sqrt u := add_le_add (hNn s hs u hu)
      (hYLow.trans (mul_le_mul_of_nonneg_left huRoot (mul_nonneg (by norm_num) hI₀)))
    _ = (D + 2*I) * Real.sqrt u := by ring
    _ ≤ B * Real.sqrt u := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Einstein
