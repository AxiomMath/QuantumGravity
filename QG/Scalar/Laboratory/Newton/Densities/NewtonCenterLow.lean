import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterTest
import QG.Scalar.Laboratory.Newton.Densities.NewtonWaveLow
import QG.Scalar.Laboratory.Newton.Densities.NewtonLocalizedVolume
import QG.Scalar.Fields.Newton.Angular.NewtonBumpLimit

/-! The combined low-frequency center bound for the installed window. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Fields
open private centerPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_compactSupport positionBump_abs_le_one
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private center_intensity_integral center_wave_test_integrable from QG.Scalar.Laboratory.Newton.Densities.NewtonCenterTest

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The intensity and wave-derivative contributions share the low test's
square-root frequency gain, uniformly over the installed window widths. -/
theorem newton_center_low : ∃ C > (0 : ℝ),
    ∀ {θ θ' : Space3 → ℝ} {ℓ R B M D u : ℝ}
      (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) → 0 ≤ B → 0 ≤ M → u ∈ Ioc (0 : ℝ) 1 →
      ∀ {y v : Amp}, X 2 y → weakNorm (newtonPoint y) ≤ 1 →
        Amplitude (weightAmp newtonInverseFrequency y) →
        normAmp (weightAmp newtonInverseFrequency y) ≤ D →
        X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
        ∀ (d a : Space3 → ℝ), Differentiable ℝ d → Differentiable ℝ (fderiv ℝ d) →
          (∀ b, |d b| ≤ B ∧ ‖fderiv ℝ d b‖ ≤ B * ℓ⁻¹ ∧
            ‖fderiv ℝ (fderiv ℝ d) b‖ ≤ B * (ℓ⁻¹)^2) →
          (∀ b, |d b| ≤ B * weakNorm (L.localize b (newtonPoint y))) →
          (∀ b, |a b| ≤ M * Real.sqrt u * normAmp v) →
          |∫ b, ‖L.wave b (newtonPoint y)‖ ^ 2 * a b +
            d b * centerPair (L.wave b) (newtonPoint y) (newtonPoint v)| ≤
            (M + C * B * D) * Real.sqrt u * normAmp v := by
  obtain ⟨K, hK, hWave⟩ := newton_wave_low
  obtain ⟨V, hV, hVolume⟩ := newton_localized_volume
  obtain ⟨_, _, hBump⟩ := newton_bump_bound
  let A := max 1 V
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  refine ⟨K * A, mul_pos hK hA, ?_⟩
  intro θ θ' ℓ R B M D u L hℓ hθ hθ₁ hθR hθ' hθ'₁ hB hM hu
    y v hy hWeak hyW hD hv hSupport d a hd₁ hd₂ hJet hLocal ha
  let B' := A * B
  have hBB' : B ≤ B' := le_mul_of_one_le_left hB hA₁
  have hB' : 0 ≤ B' := hB.trans hBB'
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hG : Measurable (fun b : Space3 => trialPositionBump (ℓ⁻¹ • b)) :=
    (trialPositionBump_contDiff 0).continuous.measurable.comp (by fun_prop)
  have hGi : Integrable (fun b : Space3 => trialPositionBump (ℓ⁻¹ • b)) :=
    ((trialPositionBump_contDiff 0).continuous.integrable_of_hasCompactSupport
      positionBump_compactSupport).comp_smul (inv_ne_zero hℓ₀.ne')
  obtain ⟨hd, hVol⟩ := hVolume hℓ hB hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁)
    (newtonPoint y) (fun b => L.localize b (newtonPoint y))
    (fun b => trialEinsteinInstalledLocalizer_eq L hG (fun _ => positionBump_abs_le_one _)
      hGi hθ hθ₁ hθR hθ' hθ'₁ b (hBump ℓ hℓ b) (newtonPoint y))
    d hd₁.continuous.measurable hLocal
  have hVol' : ‖hd.toLp d‖ ≤ B' * (ℓ * Real.sqrt ℓ) := by
    refine hVol.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (mul_le_of_le_one_right (mul_nonneg hV.le hB) hWeak).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)
  have hJet' (b : Space3) : |d b| ≤ B' ∧ ‖fderiv ℝ d b‖ ≤ B' * ℓ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ d) b‖ ≤ B' * (ℓ⁻¹)^2 := by
    obtain ⟨h₀, h₁, h₂⟩ := hJet b
    exact ⟨h₀.trans hBB', h₁.trans (mul_le_mul_of_nonneg_right hBB' (inv_nonneg.mpr hℓ₀.le)),
      h₂.trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))⟩
  let first := fun b => ‖L.wave b (newtonPoint y)‖ ^ 2 * a b
  let wave := fun b => d b * centerPair (L.wave b) (newtonPoint y) (newtonPoint v)
  have hWavePrice : |∫ b, wave b| ≤ (K * A) * B * D * Real.sqrt u * normAmp v := by
    calc
      _ ≤ K * B' * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v :=
        hWave L hℓ hB' hu hθ (taper_abs hθ₁) hθR d hd₁ hd₂ hJet' hd hVol' hy hyW hv hSupport
      _ ≤ K * B' * D * Real.sqrt u * normAmp v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD (mul_nonneg hK.le hB')) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      _ = _ := by dsimp [B']; ring
  by_cases hInt : Integrable (first + wave)
  · have hIwave : Integrable wave :=
      center_wave_test_integrable L hθ (taper_abs hθ₁) hθR (newtonPoint y) (newtonPoint v)
        hd₁.continuous.measurable (fun b => (hJet b).1)
    have hIfirst : Integrable first := by
      simpa only [add_sub_cancel_right] using hInt.sub hIwave
    obtain ⟨hIntensity, hMass⟩ :=
      center_intensity_integral L hθ (taper_abs hθ₁) hθR (newtonPoint y) hWeak
    let P := M * Real.sqrt u * normAmp v
    have hP : 0 ≤ P := mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hFirstPrice : |∫ b, first b| ≤ P := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hIntensity.mul_const P) (Eventually.of_forall fun b => ?_)).trans ?_
      · dsimp only [first]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (ha b) (sq_nonneg _)
      · rw [integral_mul_const]
        exact mul_le_of_le_one_left hP hMass
    change |∫ b, first b + wave b| ≤ _
    rw [integral_add hIfirst hIwave]
    exact ((abs_add_le _ _).trans (add_le_add hFirstPrice hWavePrice)).trans_eq (by dsimp [P]; ring)
  · change |∫ b, (first + wave) b| ≤ _
    have hD₀ : 0 ≤ D := (Real.sqrt_nonneg _).trans hD
    rw [integral_undef hInt, abs_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg hM
      (mul_nonneg (mul_nonneg (mul_pos hK hA).le hB) hD₀)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end QG.Scalar.Laboratory
