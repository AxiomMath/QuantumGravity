import QG.Scalar.Geometry.Dirichlet.FluxLaw

/-! Quadratic energy and flux comparisons for a moving reference amplitude. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry.Dirichlet (fluxAmp fluxAmp_bound)
open private flux_eq_pair xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw

set_option autoImplicit false

private theorem moving_flux_component_bound (i : Axis) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) :
    |flux u i - flux v i| ≤ (normAmp u + normAmp v) * normAmp (u - v) := by
  have hX {f : Amp} (hf : Amplitude f) : X 0 f := by
    simpa only [X, xWeight_zero] using hf
  have hFlux {f : Amp} (hf : Amplitude f) :
      Amplitude (fluxAmp i f) ∧ normAmp (fluxAmp i f) ≤ normAmp f := by
    simpa only [X, xNorm, xWeight_zero] using fluxAmp_bound i (hX hf)
  have hDiff := amplitude_sub hu hv
  have hSub : fluxAmp i (u - v) = fluxAmp i u - fluxAmp i v := by
    funext k
    exact smul_sub _ _ _
  have hPair : pairAmp (fluxAmp i u) u - pairAmp (fluxAmp i v) v =
      pairAmp (fluxAmp i (u - v)) u + pairAmp (fluxAmp i v) (u - v) := by
    rw [← ampLp_inner (hFlux hu).1 hu, ← ampLp_inner (hFlux hv).1 hv,
      ← ampLp_inner (hFlux hDiff).1 hu, ← ampLp_inner (hFlux hv).1 hDiff,
      hSub, ampLp_sub (hFlux hu).1 (hFlux hv).1, ampLp_sub hu hv,
      inner_sub_left, inner_sub_right]
    abel
  rw [flux_eq_pair i (hX hu), flux_eq_pair i (hX hv), ← Complex.sub_re, hPair]
  calc
    _ ≤ ‖pairAmp (fluxAmp i (u - v)) u + pairAmp (fluxAmp i v) (u - v)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖pairAmp (fluxAmp i (u - v)) u‖ + ‖pairAmp (fluxAmp i v) (u - v)‖ :=
      norm_add_le _ _
    _ ≤ normAmp (u - v) * normAmp u + normAmp v * normAmp (u - v) :=
      add_le_add
        ((pair_bound (hFlux hDiff).1 hu).trans
          (mul_le_mul_of_nonneg_right (hFlux hDiff).2 (Real.sqrt_nonneg _)))
        ((pair_bound (hFlux hv).1 hDiff).trans
          (mul_le_mul_of_nonneg_right (hFlux hv).2 (Real.sqrt_nonneg _)))
    _ = _ := by ring

/-- A small amplitude difference makes both quadratic readouts agree
asymptotically whenever the moving reference has bounded amplitude norm. -/
theorem moving_flux_difference {y z : ℕ → Amp}
    (hy : ∀ n, Amplitude (y n)) (hz : ∀ n, Amplitude (z n))
    (h : Tendsto (fun n => normAmp (y n - z n)) atTop (𝓝 0))
    (hBound : ∃ C : ℝ, ∀ᶠ n in atTop, normAmp (z n) ≤ C) :
    Tendsto (fun n => normAmp (y n)^2 - normAmp (z n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => flux (y n) - flux (z n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hBound
  have hNorm (n : ℕ) : |normAmp (y n) - normAmp (z n)| ≤ normAmp (y n - z n) := by
    rw [← ampLp_norm (hy n), ← ampLp_norm (hz n),
      ← ampLp_norm (amplitude_sub (hy n) (hz n)), ampLp_sub (hy n) (hz n)]
    exact abs_norm_sub_norm_le _ _
  have hSum : ∀ᶠ n in atTop, normAmp (y n) + normAmp (z n) ≤ 2*C+1 := by
    filter_upwards [hC, h.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with n hzn hSmall
    linarith [(le_abs_self _).trans (hNorm n)]
  have hMajor : Tendsto (fun n => (2*C+1) * normAmp (y n - z n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (2*C+1)
  constructor
  · apply squeeze_zero_norm' (a := fun n => (2*C+1) * normAmp (y n - z n)) _ hMajor
    filter_upwards [hSum] with n hn
    have hNonneg : 0 ≤ normAmp (y n) + normAmp (z n) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, show normAmp (y n)^2 - normAmp (z n)^2 =
        (normAmp (y n) - normAmp (z n)) * (normAmp (y n) + normAmp (z n)) by ring, abs_mul,
      abs_of_nonneg hNonneg]
    exact (mul_le_mul (hNorm n) hn hNonneg (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  · have hCoord : Tendsto (fun n i => flux (y n) i - flux (z n) i)
        atTop (𝓝 (0 : Axis → ℝ)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      change Tendsto (fun n => flux (y n) i - flux (z n) i) atTop (𝓝 (0 : ℝ))
      apply squeeze_zero_norm' (a := fun n => (2*C+1) * normAmp (y n - z n)) _ hMajor
      filter_upwards [hSum] with n hn
      rw [Real.norm_eq_abs]
      exact (moving_flux_component_bound i (hy n) (hz n)).trans
        (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))
    have hTo : Continuous (WithLp.toLp 2 : (Axis → ℝ) → Space3) := by fun_prop
    simpa only [WithLp.toLp_zero, Function.comp_def, ← Pi.sub_def, WithLp.toLp_sub,
      WithLp.toLp_ofLp] using
      (hTo.tendsto (0 : Axis → ℝ)).comp hCoord

end QG.Scalar.Dynamics.Einstein
