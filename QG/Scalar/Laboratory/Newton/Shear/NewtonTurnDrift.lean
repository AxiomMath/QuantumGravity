import QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
import QG.Scalar.Integration.Propagation.RegisteredComovingDual
import QG.Scalar.Integration.Propagation.RegisteredComovingShear

/-! The high-weight drift of the fitted center with an ordinary polynomial input. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredQuiet
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private correction_inner from QG.Scalar.Fields.Operators.Centres
open private newton_drift_eq_correction from QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A uniform ordinary order-67 incident bound pays the full label weight
of order 65 on the difference between the fitted and incident centers. -/
theorem newton_turn_drift {c : Constants} (A : Shear c) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (poly 67) f) → normAmp (weightAmp (poly 67) f) ≤ R →
      let y := responseLargeKickCenterLabel A hL f
      Amplitude (weightAmp (labelWeight 65) (y - f)) ∧
        normAmp (weightAmp (labelWeight 65) (y - f)) ≤ L^(1/4 : ℝ) := by
  obtain ⟨C,hC,hPrice⟩ := shear_price A 65
  let P := (3 / c.hbar) * C * R^2
  have hCoeff : 0 ≤ 3 / c.hbar := div_nonneg (by norm_num) c.quantum.le
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hCoeff hC) (pow_nonneg hR 2)
  have hDen : 0 < 1+P := by positivity
  have hPaid : ∀ᶠ L : ℝ in atTop, P * scaleCost L ^ 68 ≤ L^(1/4 : ℝ) := by
    have hLog : ∀ᶠ L : ℝ in atTop, scaleCost L ^ 68 ≤ (1+P)⁻¹ * L^(1/4 : ℝ) := by
      simpa only [mul_one] using scaleCost_pow_eventually_le one_pos
        (by norm_num : (0 : ℝ) < 1/4) (inv_pos.mpr hDen) 68
    filter_upwards [hLog, eventually_ge_atTop (0 : ℝ)] with L hLog hL
    calc
      _ ≤ P * ((1+P)⁻¹ * L^(1/4 : ℝ)) := mul_le_mul_of_nonneg_left hLog hP
      _ = (P / (1+P)) * L^(1/4 : ℝ) := by rw [div_eq_mul_inv P (1+P), mul_assoc P]
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hL _)
        ((div_le_one hDen).mpr (le_add_of_nonneg_left zero_le_one))
  filter_upwards [hPaid] with L hPaid
  intro hL f hf hw hSize y
  let U := dilationFrame hL
  let u := shift (dilate L f)
  let w := (A.form u).drift (-1 / c.hbar)
  let b := U.symm w
  let q := L • b
  have hInner (d : realFrameSpace) : ⟪q, d⟫_ℝ = L * (3/c.hbar) * A.A u u (U d) := by
    have hPull : ⟪b, d⟫_ℝ = ⟪w, U d⟫_ℝ := by
      rw [← show U b = w from U.apply_symm_apply w]
      exact (U.inner_map_map b d).symm
    rw [show ⟪q, d⟫_ℝ = L * ⟪b, d⟫_ℝ from real_inner_smul_left b d L, hPull]
    dsimp only [w, u]
    rw [newton_drift_eq_correction, correction_inner, mul_assoc]
  have hTest (v d : realFrameSpace)
      (hd : frameRep d =ᵐ[volume] weightAmp (labelWeight 65) (frameRep v)) :
      |⟪q, d⟫_ℝ| ≤ L^(1/4 : ℝ) * ‖v‖ := by
    have hShear := hPrice hL hf hw v d hd
    change |A.A u u (U d)| ≤
      C * scaleCost L ^ 68 / L * normAmp (weightAmp (poly 67) f)^2 * ‖v‖ at hShear
    have hC₀ : 0 ≤ C * scaleCost L ^ 68 / L :=
      div_nonneg (mul_nonneg hC (pow_nonneg (zero_le_one.trans (scaleCost_one hL)) _)) hL.le
    rw [hInner, abs_mul, abs_of_nonneg (mul_nonneg hL.le hCoeff)]
    calc
      _ ≤ (L * (3/c.hbar)) * (C * scaleCost L ^ 68 / L * R^2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (hShear.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSize 2) hC₀)
            (norm_nonneg _))) (mul_nonneg hL.le hCoeff)
      _ = (P * scaleCost L ^ 68) * ‖v‖ := by dsimp only [P]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hPaid (norm_nonneg _)
  have hDual := weighted_dual 65 q (Real.rpow_nonneg hL.le _) hTest
  have hDrift : (A.form (shift (dilate L (L • f)))).drift (-1 / c.hbar) = L^2 • w := by
    rw [show L • f = (L : ℂ) • f by rfl, dilate_smul_amp]
    exact A.wick_drift_smul (dilate_valid hL hf) L _
  have hSubtract : y-f = (L : ℂ)⁻¹ • configuration (L^2 • b) := by
    dsimp only [y, responseLargeKickCenterLabel]
    rw [hDrift, map_smul, add_sub_cancel_left]
  have he : y-f =ᵐ[volume] configuration q := by
    filter_upwards [config_smul (L^2) b, config_smul L b] with k hk hs
    rw [hSubtract, show q = L • b from rfl, hs]
    simp only [Pi.smul_apply, hk]
    rw [smul_smul, pow_two, Complex.ofReal_mul, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul]
  have heW : weightAmp (labelWeight 65) (y-f) =ᵐ[volume] weightAmp (labelWeight 65) (configuration q) :=
    he.mono fun k hk => by simp only [weightAmp, hk]
  exact ⟨(amplitude_congr heW).mpr hDual.1, (normAmp_congr heW).trans_le hDual.2⟩

end QG.Scalar.Laboratory
