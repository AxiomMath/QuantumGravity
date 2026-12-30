import QG.Scalar.Laboratory.Newton.Densities.NewtonTestAdjoint
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledBump
import QG.Scalar.Laboratory.Newton.Densities.NewtonPositionVolume

/-! The installed localization of a low-frequency test and its weak adjoint. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Geometry.Dirichlet
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- One constant bounds the installed localization of low input and
the propagation of the resulting test norm through the weak adjoint. -/
theorem newton_test_localizer : ∃ C > (0 : ℝ),
    ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ} (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
    1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
    (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
    Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) → ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 → ∀ b : Space3,
    (∀ {v : Amp}, X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
      NewtonTestBound u (max u ℓ⁻¹) (C * normAmp v) (L.localize b (newtonPoint v))) ∧
    (∀ {A : ℝ} {z : ↥freeSpace}, NewtonTestBound u (max u ℓ⁻¹) A z →
      ∃ w : ↥freeSpace, (∀ x, trialWeakPhasePair (L.localize b x) z = trialWeakPhasePair x w) ∧
        NewtonTestBound u (max u ℓ⁻¹) (C * A) w) := by
  obtain ⟨D, hD, hDerivative⟩ := newton_scaled_bump
  obtain ⟨V, hV, hVolume⟩ := newton_position_bump_volume
  obtain ⟨K, hK, hLow⟩ := newton_screen_low
  let B := max D V
  let C := max (K * B) (13 * B)
  have hB : 0 < B := hD.trans_le (le_max_left _ _)
  refine ⟨C, (mul_pos hK hB).trans_le (le_max_left _ _), ?_⟩
  intro θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ u hu b
  let S := max u ℓ⁻¹
  let f := trialEinsteinPositionBump trialPositionBump ℓ b
  have hUS : u ≤ S := le_max_left _ _
  have hS : 0 < S := hu.1.trans_le hUS
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hInv : 0 ≤ ℓ⁻¹ := inv_nonneg.mpr hℓ₀.le
  obtain ⟨h₁, h₂, hDeriv⟩ := hDerivative hℓ b
  have hWindow (a : Space3) : |f a| ≤ B ∧ ‖fderiv ℝ f a‖ ≤ B * ℓ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ f) a‖ ≤ B * ℓ⁻¹ ^ 2 :=
    ⟨(hDeriv a).1.trans (le_max_left _ _),
      (hDeriv a).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hInv),
      (hDeriv a).2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hWindowUnscaled : trialEinsteinMultiplierBound f B := by
    refine ⟨h₁, h₂, fun a => ⟨(hWindow a).1, ?_, ?_⟩⟩
    · exact (hWindow a).2.1.trans (mul_le_of_le_one_right hB.le (inv_le_one_of_one_le₀ hℓ))
    · have hInvSq : ℓ⁻¹ ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hInv (inv_le_one_of_one_le₀ hℓ) 2
      exact (hWindow a).2.2.trans (mul_le_of_le_one_right hB.le hInvSq)
  have hWindowScaled (a : Space3) : |f a| ≤ B ∧ ‖fderiv ℝ f a‖ ≤ B * S ∧
      ‖fderiv ℝ (fderiv ℝ f) a‖ ≤ B * S ^ 2 :=
    ⟨(hWindow a).1, (hWindow a).2.1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hB.le),
      (hWindow a).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hInv (le_max_right _ _) 2) hB.le)⟩
  obtain ⟨_, _, hMem, hVol⟩ := hVolume hℓ b
  have hVolB : ‖hMem.toLp f‖ ≤ B * (ℓ * Real.sqrt ℓ) :=
    hVol.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hMeas : Measurable (fun y : Space3 => trialPositionBump (ℓ⁻¹ • y)) :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul ℓ⁻¹)).measurable
  have hAbs (a : Space3) : |trialPositionBump (ℓ⁻¹ • a)| ≤ 1 :=
    (abs_of_nonneg (trialPositionBump_range _).1).trans_le (trialPositionBump_range _).2
  have hFactor (x : ↥freeSpace) := trialEinsteinInstalledLocalizer_eq L hMeas hAbs
    (trialPositionBump_scaled_integrable ℓ hℓ₀) hθ hθ₁ hθR hθ' hθ'₁ b hWindowUnscaled x
  constructor
  · intro v hv hs
    have h := hLow hu.1 hℓ hB.le h₁ h₂ hWindow hMem hVolB
      hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁) hv hs (hFactor (newtonPoint v))
    exact h.mono hu.1 hUS (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro A z hz
    obtain ⟨w, hPair, hw⟩ := newton_test_adjoint hS hWindowUnscaled hWindowScaled
      hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁) (L.localize b) hFactor hz
    exact ⟨w, hPair, hw.mono hu.1 hUS
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ((norm_nonneg _).trans hz.2))⟩

end QG.Scalar.Laboratory
