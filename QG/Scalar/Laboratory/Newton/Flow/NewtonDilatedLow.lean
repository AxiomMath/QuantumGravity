import QG.Scalar.Laboratory.Newton.Flow.NewtonLowTest

/-! Inverse-frequency data and low-frequency tests under physical dilation. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Physical dilation at a ratio at least one preserves the low test support
and scales the inverse-frequency norm by the ratio times its square root. -/
theorem newton_dilated_low {s u : ℝ} (hs : 1 ≤ s) (hu : 0 < u) {y v : Amp}
    (hy : X 2 y) (hw : Amplitude (weightAmp newtonInverseFrequency y))
    (hv : X 2 v) (hsup : ∀ k : Space3, u ≤ ‖k‖ → v k = 0) :
    let Y := dilatedEnergy s y
    let V := dilatedEnergy s v
    let D := newtonPhaseDilation (zero_lt_one.trans_le hs)
    X 2 Y ∧ Amplitude (weightAmp newtonInverseFrequency Y) ∧ X 2 V ∧
      (∀ k : Space3, u ≤ ‖k‖ → V k = 0) ∧
      newtonPoint Y = D (newtonPoint y) ∧ newtonPoint V = D (newtonPoint v) ∧
      normAmp (weightAmp newtonInverseFrequency Y) =
        s * Real.sqrt s * normAmp (weightAmp newtonInverseFrequency y) ∧
      normAmp V = Real.sqrt s * normAmp v := by
  intro Y V D
  have hPos : 0 < s := zero_lt_one.trans_le hs
  have hY : X 2 Y := (dilatedEnergy_X_of_pos hPos hy).1
  have hV : X 2 V := (dilatedEnergy_X_of_pos hPos hv).1
  let W := weightAmp newtonInverseFrequency y
  have hWeight : weightAmp newtonInverseFrequency Y = (s : ℂ) • dilatedEnergy s W := by
    funext k i
    have hInv : newtonInverseFrequency k = s * newtonInverseFrequency (s • k) := by
      change ‖k‖⁻¹ = s * ‖s • k‖⁻¹
      rw [norm_smul, Real.norm_of_nonneg hPos.le, mul_inv_rev, mul_left_comm,
        mul_inv_cancel₀ hPos.ne', mul_one]
    simp only [Y, W, weightAmp, dilatedEnergy, Pi.smul_apply, smul_eq_mul]
    rw [hInv, Complex.ofReal_mul]
    ring
  have hWeighted : weightAmp newtonInverseFrequency Y =
      ((s * Real.sqrt s : ℝ) : ℂ) • dilate s W := by
    rw [hWeight, dilatedEnergy_eq_weighted hPos]
    change (s : ℂ) • ((Real.sqrt s : ℂ) • dilate s W) = _
    rw [smul_smul, Complex.ofReal_mul]
  have hWD : Amplitude (dilate s W) := dilate_valid hPos hw
  refine ⟨hY, hWeighted.symm ▸ amplitude_smul _ hWD, hV, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : u ≤ ‖s • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hPos.le]
      exact (le_mul_of_one_le_left hu.le hs).trans (mul_le_mul_of_nonneg_left hk hPos.le)
    funext i
    simp [V, dilatedEnergy, hsup _ hk']
  · rw [newton_point_eq hY, newton_point_eq hy]
    exact (newtonPhaseDilation_apply hPos hy).symm
  · rw [newton_point_eq hV, newton_point_eq hv]
    exact (newtonPhaseDilation_apply hPos hv).symm
  · rw [hWeighted, ← ampLp_norm (amplitude_smul _ hWD), ampLp_smul _ hWD, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hPos.le (Real.sqrt_nonneg _)),
      ampLp_norm hWD]
    simp only [normAmp, dilate_pair hPos, W]
  · rw [← weakNorm_physical hV, ← newtonPhaseDilation_apply hPos hv,
      newtonPhaseDilation_weakNorm hPos, weakNorm_physical hv]

end QG.Scalar.Laboratory
