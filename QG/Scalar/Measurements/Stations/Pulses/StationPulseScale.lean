import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope

/-! Affine scaling preserves both exact station cancellations. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def scaledPulse (h : ℝ → ℝ) (σ t : ℝ) : ℝ := σ⁻¹ * h (t / σ)

private theorem scaledPulse_law {h : ℝ → ℝ} (hp : pulse h 1) {σ : ℝ} (hσ : 0 < σ) :
    pulse (scaledPulse h σ) σ := by
  have hUnit : (1 : ℝ) = σ / σ := (div_self hσ.ne').symm
  have hNeg : (-1 : ℝ) = -σ / σ := by rw [neg_div, ← hUnit]
  have hPhase (t : ℝ) : (∫ u in -σ..t, scaledPulse h σ u) = ∫ u in (-1 : ℝ)..(t / σ), h u := by
    simp only [scaledPulse]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div h hσ.ne',
      ← hNeg, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  refine ⟨hσ, fun n => contDiff_const.mul ((hp.2.1 n).comp (by fun_prop)), ?_, ?_,
    fun t => mul_nonneg (inv_nonneg.mpr hσ.le) (hp.2.2.2.2.1 _), ?_, ?_, ?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro t ht
    have hmem : t / σ ∈ tsupport h := subset_closure (show h (t / σ) ≠ 0 from
      fun hz => ht (by simp [scaledPulse, hz]))
    obtain ⟨hLow, hHigh⟩ := hp.2.2.1 hmem
    exact ⟨by simpa using (le_div_iff₀ hσ).mp hLow, by simpa using (div_le_iff₀ hσ).mp hHigh⟩
  · intro t
    rw [scaledPulse, scaledPulse, neg_div, hp.2.2.2.1]
  · simp only [scaledPulse]
    rw [integral_const_mul, Measure.integral_comp_div h σ, abs_of_pos hσ,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
    exact hp.2.2.2.2.2.1
  · let f (t : ℝ) := cis (2 * ∫ u in (-1 : ℝ)..t, h u)
    simp_rw [hPhase]
    change (∫ t in -σ..σ, f (t / σ)) = 0
    rw [intervalIntegral.integral_comp_div f hσ.ne', ← hNeg, ← hUnit]
    rw [show (∫ t in (-1 : ℝ)..1, f t) = 0 from hp.2.2.2.2.2.2.1, smul_zero]
  · let f (t : ℝ) := cis (2 * ∫ u in (-1 : ℝ)..t, h u)
    simp_rw [hPhase]
    change (∫ t in -σ..σ, ∫ u in -σ..t, f (t / σ) * conj (f (u / σ))).im = 0
    have hInner (t : ℝ) : (∫ u in -σ..t, f (t / σ) * conj (f (u / σ))) =
        σ • (∫ u in (-1 : ℝ)..(t / σ), f (t / σ) * conj (f u)) := by
      rw [intervalIntegral.integral_comp_div (fun u => f (t / σ) * conj (f u)) hσ.ne', ← hNeg]
    simp_rw [hInner]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_div
      (fun t => ∫ u in (-1 : ℝ)..t, f t * conj (f u)) hσ.ne', ← hNeg, ← hUnit]
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      show (∫ t in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..t, f t * conj (f u)).im = 0 from hp.2.2.2.2.2.2.2,
      mul_zero, mul_zero]

private theorem scaledPulse_bounds {h : ℝ → ℝ} {M : ℝ} (hp : pulse h 1)
    (bounds : StationPulseBounds h 1 M) {σ : ℝ} (hσ : 0 < σ) :
    StationPulseBounds (scaledPulse h σ) σ M := by
  constructor
  · intro t
    rw [scaledPulse, abs_mul, abs_of_nonneg (inv_nonneg.mpr hσ.le)]
    calc
      _ ≤ σ⁻¹ * M := mul_le_mul_of_nonneg_left
        (by simpa only [div_one] using bounds.1 (t / σ)) (inv_nonneg.mpr hσ.le)
      _ = _ := by ring
  · have hDeriv (t : ℝ) : deriv (scaledPulse h σ) t = σ⁻¹ ^ 2 * deriv h (t / σ) := by
      have he := (((hp.2.1 2).differentiable (by norm_num) (t / σ)).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const σ)).const_mul σ⁻¹
      rw [show deriv (scaledPulse h σ) t = σ⁻¹ * (deriv h (t / σ) * (1 / σ)) from he.deriv]
      ring
    simp only [hDeriv, abs_mul, abs_of_nonneg (sq_nonneg (σ⁻¹ : ℝ))]
    rw [integral_const_mul, Measure.integral_comp_div (fun t => |deriv h t|) σ, abs_of_pos hσ,
      smul_eq_mul, ← mul_assoc, show σ⁻¹ ^ 2 * σ = σ⁻¹ from by field_simp, div_eq_inv_mul M σ]
    exact mul_le_mul_of_nonneg_left (by simpa only [div_one] using bounds.2) (inv_nonneg.mpr hσ.le)

/-- One exact unit-scale profile gives every positive scale and one common constant. -/
theorem stationPulse_exists_of_unit {h : ℝ → ℝ} (hp : pulse h 1) :
    ∃ M > 0, ∀ σ > 0, ∃ q, pulse q σ ∧ StationPulseBounds q σ M := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hp.2.1 0).continuous.continuousOn
  let M := max 1 (max K (∫ t, |deriv h t|))
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hBounds : StationPulseBounds h 1 M := by
    simp only [StationPulseBounds, div_one]
    refine ⟨fun t => ?_, (le_max_right K _).trans (le_max_right 1 _)⟩
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · rw [← Real.norm_eq_abs]
      exact (hK t ht).trans ((le_max_left K _).trans (le_max_right 1 _))
    · rw [image_eq_zero_of_notMem_tsupport (fun he => ht (hp.2.2.1 he)), abs_zero]
      exact hM.le
  exact ⟨M, hM, fun σ hσ => ⟨scaledPulse h σ, scaledPulse_law hp hσ, scaledPulse_bounds hp hBounds hσ⟩⟩

end QG.Scalar.Measurements.Stations
