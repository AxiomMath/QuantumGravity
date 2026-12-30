import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterLow
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian

/-! The actual installed center mass derivative tested by the low center estimate. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private centerPair intensity localDensity localDensityDeriv
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_compactSupport positionBump_abs_le_one
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem installed_mass_deriv_integral
    {θ θ' : Space3 → ℝ} {ℓ R : ℝ}
    (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R)
    (hℓ : 1 ≤ ℓ) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (c : Constants) (N : ℕ) (β : ℝ) (x v : ↥freeSpace) :
    fderiv ℝ (trialEinsteinCenterMass L c N β) x v =
      ∫ b, ‖L.wave b x‖ ^ 2 *
        trialWeakPhasePair (trialEinsteinDensityGradient c N β (L.localize b x)) (L.localize b v) +
        trialEinsteinDensity c N β (L.localize b x) * centerPair (L.wave b) x v := by
  have hBump := trialPositionBump_contDiff 2
  obtain ⟨_, _, hInstalled⟩ :=
    trialEinsteinInstalledLocalizer_bounds hBump positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨_, hStrong⟩ := hInstalled L hℓ hθ hθ₁ hθR hθ' hθ'₁
  have hU := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR
  have hQ := trialEinsteinInstalledLocalizer_continuous L hBump
    positionBump_compactSupport positionBump_abs_le_one hℓ hθ hθ₁ hθR hθ' hθ'₁
  have hWave (u w : ↥freeSpace) := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR u w
  have hWaveStrong (u w : ↥freeSpace) :
      (∫ b, ‖L.wave b u‖ * ‖L.wave b w‖) ≤ ‖weakHilbert‖ ^ 2 * ‖u‖ * ‖w‖ := by
    refine (hWave u w).2.trans ?_
    exact (mul_le_mul (weakHilbert.le_opNorm u) (weakHilbert.le_opNorm w)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hIntegral :=
    (trialEinsteinCenterMass_fderiv_of_centerContractions L c N β (fun b => (hStrong b).1)
      (fun u w => (hWave u w).1) hWaveStrong
      (fun n _ u => (trialEinsteinCenterTerm_continuous L c hU hQ n u).aestronglyMeasurable)
      (fun u => (trialEinsteinCenterBias_continuous L hU hQ β u).aestronglyMeasurable) x v v).1
  refine hIntegral.trans (integral_congr_ae (Eventually.of_forall fun b => ?_))
  simp only [trialEinsteinCenterDeriv, intensity, localDensity, localDensityDeriv, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]

private theorem installed_mass_low : ∃ K > (0 : ℝ),
    ∀ {θ θ' : Space3 → ℝ} {ℓ R B M u : ℝ}
      (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) → 0 ≤ B → 0 ≤ M → u ∈ Ioc (0 : ℝ) 1 →
      ∀ (c : Constants) (N : ℕ) (β : ℝ) {y v : Amp}, X 2 y → weakNorm (newtonPoint y) ≤ 1 →
        Amplitude (weightAmp newtonInverseFrequency y) → X 2 v →
        (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
        let z := fun b => L.localize b (newtonPoint y)
        let d := fun b => trialEinsteinDensity c N β (z b)
        Differentiable ℝ d → Differentiable ℝ (fderiv ℝ d) →
        (∀ b, |d b| ≤ B ∧ ‖fderiv ℝ d b‖ ≤ B * ℓ⁻¹ ∧
          ‖fderiv ℝ (fderiv ℝ d) b‖ ≤ B * (ℓ⁻¹)^2) →
        (∀ b, |d b| ≤ B * weakNorm (z b)) →
        (∀ b, |trialWeakPhasePair (trialEinsteinDensityGradient c N β (z b))
          (L.localize b (newtonPoint v))| ≤ M * Real.sqrt u * normAmp v) →
        |fderiv ℝ (trialEinsteinCenterMass L c N β) (newtonPoint y) (newtonPoint v)| ≤
          (M + K * B * normAmp (weightAmp newtonInverseFrequency y)) * Real.sqrt u * normAmp v := by
  obtain ⟨K, hK, hCenter⟩ := newton_center_low
  refine ⟨K, hK, ?_⟩
  intro θ θ' ℓ R B M u L hℓ hθ hθ₁ hθR hθ' hθ'₁ hB hM hu
    c N β y v hy hWeak hyW hv hSupport z d hd₁ hd₂ hJet hLoc hDeriv
  rw [installed_mass_deriv_integral L hℓ hθ hθ₁ hθR hθ' hθ'₁ c N β]
  exact hCenter L hℓ hθ hθ₁ hθR hθ' hθ'₁ hB hM hu hy hWeak hyW le_rfl hv hSupport
    d (fun b => trialWeakPhasePair (trialEinsteinDensityGradient c N β (z b))
      (L.localize b (newtonPoint v))) hd₁ hd₂ hJet hLoc hDeriv

end QG.Scalar.Laboratory
