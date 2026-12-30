import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular
import QG.Boson.AmpSpace

/-! Cauchy–Schwarz with opposite weights on an annular input and a compact test. -/

noncomputable section

open QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCauchyPrice (c : Constants) {V W : Type} [Norm V]
    (B : V → W → ℝ) (Z : W → Prop) (X : Amp → V) (u : W → Amp)
    {M : ℝ} (h : ∀ z, Z z → Amplitude (u z) ∧ Amplitude (toAmp c (u z)) ∧
      (∀ L ≥ (0:ℝ), (∀ y, |B y z| ≤ L * ‖y‖) → normAmp (toAmp c (u z)) ≤ M*L) ∧
      ∀ f, Annular f → B (X f) z = -2 * (pairAmp f (u z)).im) :
    ∀ f, Annular f → ∀ z, Z z → ∀ L ≥ (0:ℝ), (∀ y, |B y z| ≤ L * ‖y‖) →
      |B (X f) z| ≤ (2*M * normAmp (toEnergy c f))*L := by
  intro f hf z hz L hL hBound
  obtain ⟨hu, hWeighted, hPrice, hRead⟩ := h z hz
  have hNorm : 0 ≤ normAmp (toEnergy c f) := Real.sqrt_nonneg _
  have hPair := (Complex.abs_im_le_norm _).trans
    (pair_bound (stationAnnularEnergy c hf).1 hWeighted)
  have hTwo : (0 : ℝ) ≤ 2 := by norm_num
  rw [hRead f hf, ← stationCutPair c hf hu, abs_mul, abs_neg, abs_of_nonneg hTwo]
  calc
    _ ≤ 2 * (normAmp (toEnergy c f) * (M * L)) :=
      mul_le_mul_of_nonneg_left
        (hPair.trans (mul_le_mul_of_nonneg_left (hPrice L hL hBound) hNorm)) hTwo
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
