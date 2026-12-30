import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterTest
import QG.Scalar.Laboratory.Newton.Densities.NewtonWaveLow
import QG.Scalar.Laboratory.Newton.Densities.NewtonLocalizedVolume
import QG.Scalar.Fields.Newton.Angular.NewtonBumpLimit

/-! The low-frequency center bound at a prescribed weak radius. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory
open private centerPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_compactSupport positionBump_abs_le_one
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private center_wave_test_integrable from QG.Scalar.Laboratory.Newton.Densities.NewtonCenterTest

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The low-frequency intensity term retains the square of the incident weak
radius. The localized density bound offsets one weak radius in the wave term. -/
theorem high_low_center : ∃ C > (0 : ℝ),
    ∀ {θ θ' : Space3 → ℝ} {ℓ R B M D u d : ℝ}
      (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) → 0 ≤ B → 0 ≤ M → u ∈ Ioc (0 : ℝ) 1 → 0 < d →
      ∀ {y v : Amp}, X 2 y → weakNorm (newtonPoint y) ≤ d →
        Amplitude (weightAmp newtonInverseFrequency y) →
        normAmp (weightAmp newtonInverseFrequency y) ≤ D →
        X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
        ∀ (f a : Space3 → ℝ), Differentiable ℝ f → Differentiable ℝ (fderiv ℝ f) →
          (∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * ℓ⁻¹ ∧
            ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * (ℓ⁻¹)^2) →
          (∀ b, |f b| ≤ B / d * weakNorm (L.localize b (newtonPoint y))) →
          (∀ b, |a b| ≤ M * Real.sqrt u * normAmp v) →
          |∫ b, ‖L.wave b (newtonPoint y)‖ ^ 2 * a b +
            f b * centerPair (L.wave b) (newtonPoint y) (newtonPoint v)| ≤
            (d ^ 2 * M + C * B * D) * Real.sqrt u * normAmp v := by
  obtain ⟨K, hK, hWave⟩ := newton_wave_low
  obtain ⟨V, hV, hVolume⟩ := newton_localized_volume
  obtain ⟨_, _, hBump⟩ := newton_bump_bound
  let A := max 1 V
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  refine ⟨K * A, mul_pos hK hA, ?_⟩
  intro θ θ' ℓ R B M D u d L hℓ hθ hθ₁ hθR hθ' hθ'₁ hB hM hu hd
    y v hy hWeak hyW hD hv hSupport f a hf₁ hf₂ hJet hLocal ha
  let B' := A * B
  have hBB' : B ≤ B' := le_mul_of_one_le_left hB hA₁
  have hB' : 0 ≤ B' := hB.trans hBB'
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hG : Measurable (fun b : Space3 => trialPositionBump (ℓ⁻¹ • b)) :=
    (trialPositionBump_contDiff 0).continuous.measurable.comp (by fun_prop)
  have hGi : Integrable (fun b : Space3 => trialPositionBump (ℓ⁻¹ • b)) :=
    ((trialPositionBump_contDiff 0).continuous.integrable_of_hasCompactSupport
      positionBump_compactSupport).comp_smul (inv_ne_zero hℓ₀.ne')
  have hRatio : 0 ≤ B / d := div_nonneg hB hd.le
  obtain ⟨hf, hVol⟩ := hVolume hℓ hRatio hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁)
    (newtonPoint y) (fun b => L.localize b (newtonPoint y))
    (fun b => trialEinsteinInstalledLocalizer_eq L hG (fun _ => positionBump_abs_le_one _)
      hGi hθ hθ₁ hθR hθ' hθ'₁ b (hBump ℓ hℓ b) (newtonPoint y))
    f hf₁.continuous.measurable hLocal
  have hVol' : ‖hf.toLp f‖ ≤ B' * (ℓ * Real.sqrt ℓ) := by
    refine hVol.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      V * (B / d) * weakNorm (newtonPoint y) ≤ V * (B / d) * d :=
        mul_le_mul_of_nonneg_left hWeak (mul_nonneg hV.le hRatio)
      _ = V * B := by rw [mul_assoc, div_mul_cancel₀ _ hd.ne']
      _ ≤ B' := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  have hJet' (b : Space3) : |f b| ≤ B' ∧ ‖fderiv ℝ f b‖ ≤ B' * ℓ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B' * (ℓ⁻¹)^2 := by
    obtain ⟨h₀, h₁, h₂⟩ := hJet b
    exact ⟨h₀.trans hBB', h₁.trans (mul_le_mul_of_nonneg_right hBB' (inv_nonneg.mpr hℓ₀.le)),
      h₂.trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))⟩
  let first := fun b => ‖L.wave b (newtonPoint y)‖ ^ 2 * a b
  let wave := fun b => f b * centerPair (L.wave b) (newtonPoint y) (newtonPoint v)
  have hWavePrice : |∫ b, wave b| ≤ (K * A) * B * D * Real.sqrt u * normAmp v := by
    calc
      _ ≤ K * B' * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v :=
        hWave L hℓ hB' hu hθ (taper_abs hθ₁) hθR f hf₁ hf₂ hJet' hf hVol' hy hyW hv hSupport
      _ ≤ K * B' * D * Real.sqrt u * normAmp v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD (mul_nonneg hK.le hB')) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      _ = _ := by dsimp [B']; ring
  by_cases hInt : Integrable (first + wave)
  · have hIwave : Integrable wave :=
      center_wave_test_integrable L hθ (taper_abs hθ₁) hθR (newtonPoint y) (newtonPoint v)
        hf₁.continuous.measurable (fun b => (hJet b).1)
    have hIfirst : Integrable first := by
      simpa only [add_sub_cancel_right] using hInt.sub hIwave
    have hWavePair := trialEinsteinCenterWave_pair_of_L2 L
      (trialEinsteinTaperedPosition hθ (taper_abs hθ₁))
      (trialEinsteinTaperedPosition_ae L hθ (taper_abs hθ₁) hθR)
      (trialEinsteinTaperedPosition_norm hθ (taper_abs hθ₁)) (newtonPoint y) (newtonPoint y)
    have hIntensity : Integrable (fun b => ‖L.wave b (newtonPoint y)‖ ^ 2) := by
      simpa only [pow_two] using hWavePair.1
    have hMass : (∫ b, ‖L.wave b (newtonPoint y)‖ ^ 2) ≤ d ^ 2 := by
      have hNorm : (∫ b, ‖L.wave b (newtonPoint y)‖ ^ 2) ≤ weakNorm (newtonPoint y) ^ 2 := by
        simpa only [one_pow, one_mul, pow_two] using hWavePair.2
      exact hNorm.trans (pow_le_pow_left₀ (weakNorm_nonneg _) hWeak 2)
    let P := M * Real.sqrt u * normAmp v
    have hP : 0 ≤ P := mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hFirstPrice : |∫ b, first b| ≤ d ^ 2 * P := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hIntensity.mul_const P) (Eventually.of_forall fun b => ?_)).trans ?_
      · dsimp only [first]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (ha b) (sq_nonneg _)
      · rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right hMass hP
    change |∫ b, first b + wave b| ≤ _
    rw [integral_add hIfirst hIwave]
    exact ((abs_add_le _ _).trans (add_le_add hFirstPrice hWavePrice)).trans_eq (by dsimp [P]; ring)
  · change |∫ b, (first + wave) b| ≤ _
    have hD₀ : 0 ≤ D := (Real.sqrt_nonneg _).trans hD
    rw [integral_undef hInt, abs_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg d) hM)
      (mul_nonneg (mul_nonneg (mul_pos hK hA).le hB) hD₀)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
