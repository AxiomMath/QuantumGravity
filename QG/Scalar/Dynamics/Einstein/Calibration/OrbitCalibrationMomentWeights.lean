import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMoments
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Label amplitudes from an energy moment and the inverse moment. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private weightAmp_budget labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weighted_amp_of_bound normAmp_add_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

private theorem label_toAmp_weight_le (c : Constants) (m : ℕ) (p : Space3) :
    labelWeight m p * (Real.sqrt (c.hbar * ‖p‖))⁻¹ ≤
      ((2 : ℝ)^(m + 1) / Real.sqrt c.hbar) * (bracket p ^ m + orbitInfraWeight p) := by
  let C := (2 : ℝ)^(m + 1) / Real.sqrt c.hbar
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hBracket : 0 ≤ bracket p ^ m := pow_nonneg (Real.sqrt_nonneg _) _
  have hInfra : 0 ≤ orbitInfraWeight p := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hp : p = 0
  · subst p
    simp only [norm_zero, mul_zero, Real.sqrt_zero, inv_zero]
    exact mul_nonneg hC (add_nonneg hBracket hInfra)
  have hPos := norm_pos_iff.mpr hp
  have hFactor : (Real.sqrt (c.hbar * ‖p‖))⁻¹ =
      (Real.sqrt c.hbar)⁻¹ * ‖p‖ ^ (-1/2 : ℝ) := by
    rw [Real.sqrt_mul c.quantum.le, mul_inv_rev, mul_comm,
      Real.sqrt_eq_rpow ‖p‖, ← Real.rpow_neg hPos.le,
      show (-(1/2) : ℝ) = -1/2 by norm_num]
  rw [labelWeight, hFactor]
  by_cases hSmall : ‖p‖ ≤ 1
  · have hPow : (1 + ‖p‖)^m ≤ (2 : ℝ)^m :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hSmall]) m
    have hInfra₀ : 1 ≤ ‖p‖ ^ (-3/4 : ℝ) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hPos hSmall
        (by norm_num : (-3/4 : ℝ) ≤ 0)
    calc
      _ ≤ (2 : ℝ)^m * (2 * ‖p‖ ^ (-3/4 : ℝ)) *
          ((Real.sqrt c.hbar)⁻¹ * ‖p‖ ^ (-1/2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hPow (by linarith only [hInfra₀]) (by positivity) (by positivity))
          (by positivity)
      _ = C * orbitInfraWeight p := by
        have hExp : ‖p‖ ^ (-3/4 : ℝ) * ‖p‖ ^ (-1/2 : ℝ) = orbitInfraWeight p := by
          rw [orbitInfraWeight, ← Real.rpow_add hPos,
            show (-3/4 : ℝ) + -1/2 = -5/4 by norm_num]
        dsimp only [C]
        rw [pow_succ, div_eq_mul_inv, ← hExp]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hBracket) hC
  · have hLarge := le_of_not_ge hSmall
    have hRad : ‖p‖ ≤ bracket p := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    have hPowBracket : 0 ≤ (2 * bracket p)^m :=
      pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) _
    have hPow : (1 + ‖p‖)^m ≤ (2 * bracket p)^m :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hRad, hLarge.trans hRad]) m
    have hInfra₀ := Real.rpow_le_one_of_one_le_of_nonpos hLarge (by norm_num : (-3/4 : ℝ) ≤ 0)
    have hHalf := Real.rpow_le_one_of_one_le_of_nonpos hLarge (by norm_num : (-1/2 : ℝ) ≤ 0)
    calc
      _ ≤ (2 * bracket p)^m * 2 * (Real.sqrt c.hbar)⁻¹ :=
        mul_le_mul (mul_le_mul hPow (by linarith only [hInfra₀]) (by positivity) hPowBracket)
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hHalf (inv_nonneg.mpr (Real.sqrt_nonneg _)))
          (by positivity) (mul_nonneg hPowBracket (by norm_num))
      _ = C * bracket p ^ m := by
        dsimp only [C]
        rw [pow_succ, mul_pow, div_eq_mul_inv]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hInfra) hC

/-- A weighted energy amplitude with finite inverse moment has a valid
label amplitude, with an explicit bound on its order-`m` label norm. -/
theorem orbit_label_moments_of_energy (c : Constants) (m : ℕ) {x : Amp}
    (hx : X m x) (hInfra : Amplitude (weightAmp orbitInfraWeight x)) :
    Amplitude (toAmp c x) ∧ Amplitude (weightAmp (labelWeight m) (toAmp c x)) ∧
      normAmp (weightAmp (labelWeight m) (toAmp c x)) ≤
        ((2 : ℝ)^(m + 1) / Real.sqrt c.hbar) *
          (xNorm m x + normAmp (weightAmp orbitInfraWeight x)) := by
  let w (p : Space3) := labelWeight m p * (Real.sqrt (c.hbar * ‖p‖))⁻¹
  let W (p : Space3) := bracket p ^ m + orbitInfraWeight p
  have hMeas : Measurable w :=
    (LabelBounds.measurable_labelWeight m).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_norm)).inv)
  have hW : weightAmp W x = xWeight m x + weightAmp orbitInfraWeight x := by
    funext p
    simp only [weightAmp, W, xWeight, weightedAmp, Pi.add_apply, Complex.ofReal_add, add_smul,
      Complex.coe_smul]
  have hLabel : weightAmp w x = weightAmp (labelWeight m) (toAmp c x) := by
    funext p
    simp only [weightAmp, w, toAmp, weightedAmp, Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  obtain ⟨hw, hNorm⟩ := weightAmp_budget (Geometry.Dirichlet.amplitude_norm_of_order hx).1 hMeas
    (hW.symm ▸ amplitude_add hx hInfra)
    (by positivity : 0 ≤ (2 : ℝ)^(m + 1) / Real.sqrt c.hbar)
    (fun p => by
      rw [abs_of_nonneg (by unfold w labelWeight; positivity),
        abs_of_nonneg (by unfold W bracket orbitInfraWeight; positivity)]
      exact label_toAmp_weight_le c m p)
  rw [hLabel, hW] at hNorm
  rw [hLabel] at hw
  have ha := weighted_amp_of_bound hw (w := fun p => (labelWeight m p)⁻¹)
    (LabelBounds.measurable_labelWeight m).inv zero_le_one
    (fun p => by
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (labelWeight_ge_one m p)))]
      exact inv_le_one_of_one_le₀ (labelWeight_ge_one m p))
  have hRemove : weightedAmp (weightAmp (labelWeight m) (toAmp c x))
      (fun p => (labelWeight m p)⁻¹) = toAmp c x := by
    funext p
    simp only [weightedAmp, weightAmp, Complex.coe_smul, smul_smul,
      inv_mul_cancel₀ (zero_lt_one.trans_le (labelWeight_ge_one m p)).ne', one_smul]
  rw [hRemove] at ha
  exact ⟨ha, hw, hNorm.trans (mul_le_mul_of_nonneg_left (normAmp_add_le hx hInfra) (by positivity))⟩

end QG.Scalar.Dynamics.Einstein
