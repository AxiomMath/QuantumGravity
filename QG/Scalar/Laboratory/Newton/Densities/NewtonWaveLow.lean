import QG.Scalar.Laboratory.Newton.Densities.NewtonScreenLow
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinScreenedMultiplier

/-! The low-frequency test bound for the actual center-wave pairing. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Transferring the position multiplier onto the low test gives a square-root
frequency gain against the inverse-frequency norm of the other wave. -/
theorem newton_wave_low : ∃ C > (0 : ℝ),
    ∀ {η θ θ' : Space3 → ℝ} {ℓ R B u : ℝ} (L : TrialEinsteinCenterOperators η θ θ' ℓ R),
      1 ≤ ℓ → 0 ≤ B → u ∈ Ioc (0 : ℝ) 1 → Measurable θ → (∀ k, |θ k| ≤ 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      ∀ (d : Space3 → ℝ), Differentiable ℝ d → Differentiable ℝ (fderiv ℝ d) →
        (∀ b, |d b| ≤ B ∧ ‖fderiv ℝ d b‖ ≤ B * ℓ⁻¹ ∧
          ‖fderiv ℝ (fderiv ℝ d) b‖ ≤ B * (ℓ⁻¹)^2) →
        ∀ hd : MemLp d 2 volume, ‖hd.toLp d‖ ≤ B * (ℓ * Real.sqrt ℓ) →
          ∀ {y v : Amp}, X 2 y → Amplitude (weightAmp newtonInverseFrequency y) →
            X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
              |∫ b, d b * centerPair (L.wave b) (newtonPoint y) (newtonPoint v)| ≤
                C * B * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v := by
  obtain ⟨K, hK, hScreen⟩ := newton_screen_low
  refine ⟨4 * K, mul_pos (by norm_num) hK, ?_⟩
  intro η θ θ' ℓ R B u L hℓ hB hu hθ hθ₁ hθR d hd₁ hd₂ hJet hd hVol y v hy hyW hv hSupport
  have hInv₀ : 0 ≤ ℓ⁻¹ := inv_nonneg.mpr (zero_le_one.trans hℓ)
  have hInv : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ
  have hMultiplier : trialEinsteinMultiplierBound d B := by
    refine ⟨hd₁, hd₂, fun b => ?_⟩
    obtain ⟨h₀, h₁, h₂⟩ := hJet b
    refine ⟨h₀, h₁.trans (mul_le_of_le_one_right hB hInv),
      h₂.trans (mul_le_of_le_one_right hB ?_)⟩
    simpa only [one_pow] using pow_le_pow_left₀ hInv₀ hInv 2
  obtain ⟨g, hg, _⟩ := trialEinsteinTaperedPosition_strongPullback hMultiplier hθ hθ₁ (newtonPoint v)
  let U := trialEinsteinTaperedPosition hθ hθ₁
  let q := trialEinsteinCenterMultiply d (U (weakHilbert (newtonPoint v)))
  have hU := trialEinsteinTaperedPosition_ae L hθ hθ₁ hθR
  have hq : ⇑q =ᵐ[volume] fun b => d b • L.wave b (newtonPoint v) :=
    (trialEinsteinCenterMultiply_ae hMultiplier _).trans
      ((hU (newtonPoint v)).mono fun b hb => congrArg (d b • ·) hb)
  have hPair := trialEinsteinCenterWavePullback_pair_of_L2 L U hU d
    (newtonPoint v) g (newtonPoint y) q hq hg
  have hSwap :
      (∫ b, d b * centerPair (L.wave b) (newtonPoint y) (newtonPoint v)) =
        ∫ b, d b * centerPair (L.wave b) (newtonPoint v) (newtonPoint y) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun b => by
      simp only [centerPair_apply,
        real_inner_comm (L.wave b (newtonPoint y)) (L.wave b (newtonPoint v))]
  have hTest := hScreen hu.1 hℓ hB hd₁ hd₂ hJet hd hVol hθ hθ₁ hθ hθ₁ hv hSupport hg
  have hBound := hTest.pair hu.1 (le_max_left u ℓ⁻¹) (max_le hu.2 hInv) hy hyW
  rw [hSwap, ← hPair, weakPair_symmetric g (newtonPoint y)]
  exact hBound.trans_eq (by ring)

end QG.Scalar.Laboratory
