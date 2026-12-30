import QG.Scalar.Geometry.Normalization.Vacuum

/-! The station momentum weight and the eighth Sobolev weight define the same domain. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false

theorem stationWaveStrongWeight {b : ℝ} (hb : 0 < b) (f : Amp) :
    X 8 f ↔ Amplitude (weightedAmp f (fun p => (1+b*‖p‖)^8)) := by
  let a (p : Space3) := 1 + b * ‖p‖
  have ha (p : Space3) : 0 < a p := by dsimp [a]; positivity
  constructor
  · intro hf
    refine (weighted_amplitude_of_X hf (w := fun p => a p ^ 8)
      (by unfold a; fun_prop) (B := (1 + b) ^ 8) ?_).1
    intro p
    have hOne : 1 ≤ bracket p := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖p‖])
    have hNorm : ‖p‖ ≤ bracket p :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)
    rw [abs_of_nonneg (pow_nonneg (ha p).le 8), ← mul_pow]
    apply pow_le_pow_left₀ (ha p).le
    rw [add_mul, one_mul]
    exact add_le_add hOne (mul_le_mul_of_nonneg_left hNorm hb.le)
  · intro hf
    let g := weightedAmp f (fun p => a p ^ 8)
    let r (p : Space3) := (bracket p / a p) ^ 8
    have hZero : X 0 g := by
      change Amplitude (fun p => bracket p ^ (0 : ℕ) • g p)
      simpa only [pow_zero, one_smul] using (show Amplitude g from hf)
    have hr : Measurable r := by unfold r a bracket; fun_prop
    have hBound (p : Space3) : |r p| ≤ (1 + b⁻¹) ^ 8 * bracket p ^ (0 : ℕ) := by
      have hRatio : 0 ≤ bracket p / a p := div_nonneg (Real.sqrt_nonneg _) (ha p).le
      rw [abs_of_nonneg (pow_nonneg hRatio 8), pow_zero, mul_one]
      apply pow_le_pow_left₀ hRatio
      apply (div_le_iff₀ (ha p)).2
      have hExpand : (1 + b⁻¹) * a p = 1 + ‖p‖ + (b⁻¹ + b * ‖p‖) := by
        change (1 + b⁻¹) * (1 + b * ‖p‖) = _
        rw [add_mul, one_mul, mul_add, mul_one, ← mul_assoc b⁻¹ b,
          inv_mul_cancel₀ hb.ne', one_mul]
        ring
      calc
        bracket p ≤ 1 + ‖p‖ := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg p]⟩
        _ ≤ (1 + b⁻¹) * a p := by
          rw [hExpand]
          exact le_add_of_nonneg_right (add_nonneg (inv_nonneg.mpr hb.le)
            (mul_nonneg hb.le (norm_nonneg p)))
    have hEq : weightedAmp g r = xWeight 8 f := by
      funext p
      simp only [g, r, xWeight, weightedAmp, smul_smul, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero 8 (ha p).ne')]
    rw [X, ← hEq]
    exact (weighted_amplitude_of_X hZero hr hBound).1

end QG.Scalar.Measurements.Stations
