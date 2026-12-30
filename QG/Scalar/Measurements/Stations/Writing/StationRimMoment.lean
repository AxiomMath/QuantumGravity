import QG.Scalar.Measurements.Survey.Apparatus.NativePilotClipForm

/-! A Fourier moment uniform in the rim scale. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- The first and second absolute Fourier moments control the scaled
integral of any difference with linear and quadratic growth in time. -/
theorem stationRimMoment (f : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Hilbert} {d : ℝ}, 1 ≤ d →
      ∀ (u v : ℝ → Y.E) {B : ℝ}, 0 ≤ B →
      Integrable (fun ξ : ℝ => (𝓕 f) ξ • u (2 * Real.pi * ξ / d)) →
      Integrable (fun ξ : ℝ => (𝓕 f) ξ • v (2 * Real.pi * ξ / d)) →
      (∀ t, ‖u t - v t‖ ≤ B * (|t| + t^2)) →
      ‖(d:ℂ) • (∫ ξ : ℝ, (𝓕 f) ξ • u (2 * Real.pi * ξ / d)) -
        (d:ℂ) • (∫ ξ : ℝ, (𝓕 f) ξ • v (2 * Real.pi * ξ / d))‖ ≤ C * B := by
  let k (ξ : ℝ) := 2 * Real.pi * ξ
  let m (ξ : ℝ) := ‖(𝓕 f) ξ‖ * (|k ξ| + (k ξ)^2)
  have hm : Integrable m := by
    have h₁ := ((𝓕 f).integrable_pow_mul volume 1).const_mul |2 * Real.pi|
    have h₂ := ((𝓕 f).integrable_pow_mul volume 2).const_mul ((2 * Real.pi)^2)
    convert h₁.add h₂ using 1
    ext ξ
    simp only [m, k, Pi.add_apply, abs_mul, Real.norm_eq_abs, pow_one, sq_abs]
    ring
  refine ⟨∫ ξ, m ξ, integral_nonneg (fun ξ => by dsimp only [m]; positivity), ?_⟩
  intro Y d hd u v B hB hu hv hUV
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  let w (ξ : ℝ) := (𝓕 f) ξ • (u (k ξ / d) - v (k ξ / d))
  have hw : Integrable w := (hu.sub hv).congr (ae_of_all _ fun ξ => by
    change (𝓕 f) ξ • u (k ξ / d) - (𝓕 f) ξ • v (k ξ / d) = w ξ
    exact (smul_sub _ _ _).symm)
  have hScale (a : ℝ) : d * (|a / d| + (a / d)^2) ≤ |a| + a^2 := by
    calc
      _ = |a| + a^2 / d := by
        rw [abs_div, abs_of_pos hd₀]
        field_simp [hd₀.ne']
      _ ≤ _ := add_le_add le_rfl (div_le_self (sq_nonneg _) hd)
  have hPoint (ξ : ℝ) : d * ‖w ξ‖ ≤ m ξ * B := by
    rw [show ‖w ξ‖ = ‖(𝓕 f) ξ‖ * ‖u (k ξ / d) - v (k ξ / d)‖ from norm_smul _ _]
    calc
      _ ≤ d * (‖(𝓕 f) ξ‖ * (B * (|k ξ / d| + (k ξ / d)^2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hUV (k ξ / d)) (norm_nonneg _)) hd₀.le
      _ = (‖(𝓕 f) ξ‖ * B) * (d * (|k ξ / d| + (k ξ / d)^2)) := by ring
      _ ≤ (‖(𝓕 f) ξ‖ * B) * (|k ξ| + (k ξ)^2) :=
        mul_le_mul_of_nonneg_left (hScale (k ξ)) (mul_nonneg (norm_nonneg _) hB)
      _ = _ := by dsimp only [m]; ring
  have hDiff : (∫ ξ : ℝ, (𝓕 f) ξ • u (k ξ / d)) -
      (∫ ξ : ℝ, (𝓕 f) ξ • v (k ξ / d)) = ∫ ξ, w ξ := by
    rw [← integral_sub hu hv]
    simp only [w, k, smul_sub]
  change ‖(d : ℂ) • (∫ ξ : ℝ, (𝓕 f) ξ • u (k ξ / d)) -
    (d : ℂ) • (∫ ξ : ℝ, (𝓕 f) ξ • v (k ξ / d))‖ ≤ _
  rw [← smul_sub, hDiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd₀]
  calc
    _ ≤ d * (∫ ξ, ‖w ξ‖) := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hd₀.le
    _ = ∫ ξ, d * ‖w ξ‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ ξ, m ξ * B := integral_mono (hw.norm.const_mul d) (hm.mul_const B) hPoint
    _ = _ := integral_mul_const _ _

end QG.Scalar.Measurements.Stations
