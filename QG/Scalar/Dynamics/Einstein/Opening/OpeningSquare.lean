import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Scalar.Geometry.Flow.WordNorm

/-! Norm and squared-norm comparison on a normalized opening ray. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Geometry
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq xNorm_zero_eq_normAmp)
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian

set_option autoImplicit false

/-- An arbitrarily small relative error in the unweighted energy amplitude
gives the corresponding relative squared-norm estimate. -/
theorem opening_norm_square {c : Constants} {p : ℕ → Amp} {u : ℕ → Label} {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hu : ∀ n, freeEnergy (u n) = 1) (hp : ∀ n, SmoothEnergy (p n))
    (hClose : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      xNorm 0 (p n - energyData c (b n • u n)) ≤ δ * b n) :
    (∀ᶠ n in atTop, normAmp (p n) ≤ 2 * b n) ∧
      ∀ η > (0 : ℝ), ∀ᶠ n in atTop, |normAmp (p n)^2 - (b n)^2| ≤ η * (b n)^2 := by
  let w (n : ℕ) := energyData c (b n • u n)
  have hNorm (n : ℕ) : normAmp (w n) = b n := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (hb n).le).mp
    change normAmp (energyData c (b n • u n)) ^ 2 = (b n)^2
    rw [← freeEnergy_eq_normAmp_sq c (b n • u n), freeEnergy_smul, hu n, mul_one]
  have hDiff (n : ℕ) : |normAmp (p n) - b n| ≤ normAmp (p n - w n) := by
    have hP : Amplitude (p n) := by
      have h := hp n 0
      change Amplitude (fun k => ScalarModel.bracket k ^ (0 : ℕ) • p n k) at h
      simpa only [pow_zero, one_smul] using h
    have hW : Amplitude (w n) := energyData_amplitude c (b n • u n)
    rw [← hNorm n, ← ampLp_norm hP, ← ampLp_norm hW,
      ← ampLp_norm (amplitude_sub hP hW), ampLp_sub hP hW]
    exact abs_norm_sub_norm_le _ _
  have hError (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, |normAmp (p n) - b n| ≤ δ * b n := by
    filter_upwards [hClose δ hδ] with n hn
    exact (hDiff n).trans (by simpa only [w, xNorm_zero_eq_normAmp] using hn)
  have hBound : ∀ᶠ n in atTop, normAmp (p n) ≤ 2 * b n := by
    filter_upwards [hError 1 zero_lt_one] with n hn
    have h := (le_abs_self _).trans hn
    linarith only [h]
  refine ⟨hBound, fun η hη => ?_⟩
  have hThird : 0 < η / 3 := div_pos hη (by norm_num)
  filter_upwards [hBound, hError (η / 3) hThird] with n hn hNear
  have hSum : normAmp (p n) + b n ≤ 3 * b n := by linarith only [hn]
  have hSum₀ : 0 ≤ normAmp (p n) + b n := add_nonneg (Real.sqrt_nonneg _) (hb n).le
  calc
    _ = |(normAmp (p n) - b n) * (normAmp (p n) + b n)| := by ring_nf
    _ = |normAmp (p n) - b n| * (normAmp (p n) + b n) := by
      rw [abs_mul, abs_of_nonneg hSum₀]
    _ ≤ (η / 3 * b n) * (3 * b n) :=
      mul_le_mul hNear hSum hSum₀ (mul_nonneg hThird.le (hb n).le)
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
