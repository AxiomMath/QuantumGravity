import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadings

/-! The first activation reading is bounded by one weighted energy norm. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private trialLength_pos from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false

theorem broad_trial_lambda {c : Constants} (F : Canonical.CellRegion.Profiles) {j : ℕ}
    (hj : 3 ≤ j) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ζ : ℝ → ℝ) {f : Amp}
    (hy : X 1 (toEnergy c f)) :
    newtonReading f l r (newtonActivationLeg c F j r ζ 1) ≤
      2 * (j : ℝ) * c.length / c.mass * xNorm 1 (toEnergy c f)^2 := by
  let q := l / r
  let ω (k : Space3) := q⁻¹ * (c.length * ‖k‖)
  let K := 2 * (j : ℝ) * q⁻¹ * c.length
  have hq : 0 < q := div_pos hl hr
  have hjReal : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj₂ : 0 < 2 * (j : ℝ) := mul_pos (by norm_num) hjReal
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg hj₂.le (inv_pos.mpr hq).le) (trialLength_pos (c := c)).le
  have hLambda (k : Space3) : F.lambda j (ω k)^2 ≤ K * ‖k‖ := by
    by_cases hz : F.lambda j (ω k) = 0
    · rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg hK (norm_nonneg k)
    · have hSupport : ω k ∈ tsupport (F.lambda j) :=
        subset_closure (show ω k ∈ Function.support (F.lambda j) from hz)
      have hLower := mul_lt_mul_of_pos_left (F.lambdaSupport j hj hSupport).1 hj₂
      rw [mul_inv_cancel₀ hj₂.ne'] at hLower
      have hRange := F.lambdaRange j (ω k)
      calc
        _ ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hRange.1 hRange.2 2
        _ ≤ 2 * (j : ℝ) * ω k := hLower.le
        _ = _ := by dsimp only [K, ω]; ring
  have hWeight (k : Space3) :
      ScalarModel.sq (xWeight 1 (toEnergy c f)) k = bracket k^2 * ScalarModel.sq (toEnergy c f) k := by
    simp only [ScalarModel.sq, xWeight, weightedAmp, pow_one, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _), mul_pow, Finset.mul_sum]
  have hDensity : Integrable (ScalarModel.sq (xWeight 1 (toEnergy c f))) volume :=
    integrable_finsetSum _ fun i _ => sqInt (hy.1 i)
  have hIntegral : (∫ k, F.lambda j (ω k)^2 * ScalarModel.sq (toEnergy c f) k) ≤
      K * xNorm 1 (toEnergy c f)^2 := calc
    _ ≤ ‖∫ k, F.lambda j (ω k)^2 * ScalarModel.sq (toEnergy c f) k‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ∫ k, K * ScalarModel.sq (xWeight 1 (toEnergy c f)) k := by
      refine norm_integral_le_of_norm_le (hDensity.const_mul K) (ae_of_all _ fun k => ?_)
      have hSq : 0 ≤ ScalarModel.sq (toEnergy c f) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hBracket : ‖k‖ ≤ bracket k^2 := by
        rw [bracket, Real.sq_sqrt (by positivity)]
        nlinarith only [sq_nonneg (‖k‖ - 1/2)]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hSq), hWeight]
      calc
        _ ≤ (K * ‖k‖) * ScalarModel.sq (toEnergy c f) k :=
          mul_le_mul_of_nonneg_right (hLambda k) hSq
        _ ≤ (K * bracket k^2) * ScalarModel.sq (toEnergy c f) k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBracket hK) hSq
        _ = _ := mul_assoc _ _ _
    _ = _ := by rw [integral_const_mul, energy_annuli_density_norm _ hy, xNorm]
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  calc
    _ = (q / c.mass) * ∫ k, F.lambda j (ω k)^2 * ScalarModel.sq (toEnergy c f) k :=
      newton_soft_readings c F j hl hr ζ f (0 : Fin 6)
    _ ≤ (q / c.mass) * (K * xNorm 1 (toEnergy c f)^2) :=
      mul_le_mul_of_nonneg_left hIntegral (div_nonneg hq.le hm.le)
    _ = _ := by
      dsimp only [K]
      field_simp [hq.ne', hm.ne']

end QG.Scalar.Dynamics.Radiation
