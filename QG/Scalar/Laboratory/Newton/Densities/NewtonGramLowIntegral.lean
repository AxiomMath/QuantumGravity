import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterLow
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramIntegral
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramLocalTest

/-! Integrating the scaled center bounds for the first variation of the Gram. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private positionBump_abs_le_one positionBump_compactSupport from
  QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The integrated first variation has a uniform low-frequency bound when
the local Gram values have scaled center derivatives. -/
theorem newton_gram_low_integral : ∃ C > (0 : ℝ),
    ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ} (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
    1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
    (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
    Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
    ∀ {J u : ℝ}, 1 ≤ J → u ∈ Ioc (0 : ℝ) 1 → ∀ {y v : Amp}, X 2 y →
      weakNorm (newtonPoint y) ≤ 1 → Amplitude (weightAmp newtonInverseFrequency y) →
      X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) → (∀ b, weakNorm (L.localize b (newtonPoint y)) ≤ 1) →
    ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M),
    let d := fun b => newtonGramDensity hw hwC (L.localize b (newtonPoint y))
    Differentiable ℝ d → Differentiable ℝ (fderiv ℝ d) →
    (∀ b, |d b| ≤ J * M ∧ ‖fderiv ℝ d b‖ ≤ J * M * ℓ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ d) b‖ ≤ J * M * (ℓ⁻¹)^2) →
    |fderiv ℝ (newtonCenterGram L hw hwC) (newtonPoint y) (newtonPoint v)| ≤
      C * J * M * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v := by
  obtain ⟨K, hK, hCenter⟩ := newton_center_low
  obtain ⟨G, hG, hLocal⟩ := newton_gram_local_test
  refine ⟨G + K, add_pos hG hK, ?_⟩
  intro θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ J u hJ hu y v hy hyWeak hyW hv hSupport hz
    w M hw hwC d hd₁ hd₂ hd
  let D := normAmp (weightAmp newtonInverseFrequency y)
  let a := fun b => trialWeakPhasePair (newtonGramDensityGradient hw hwC (L.localize b (newtonPoint y)))
    (L.localize b (newtonPoint v))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have hJM : M ≤ J * M := le_mul_of_one_le_left hM hJ
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hLocalTest (b : Space3) := hLocal L hℓ hθ hθ₁ hθR hθ' hθ'₁ hw hwC hu hy hyW hv hSupport b (hz b)
  have hValue (b : Space3) : |d b| ≤ J * M * weakNorm (L.localize b (newtonPoint y)) :=
    (hLocalTest b).1.trans (mul_le_mul_of_nonneg_right hJM (weakNorm_nonneg _))
  have hPair (b : Space3) : |a b| ≤ (G * M * D) * Real.sqrt u * normAmp v := (hLocalTest b).2
  have hInt := hCenter L hℓ hθ hθ₁ hθR hθ' hθ'₁ (hM.trans hJM) (by positivity)
    hu hy hyWeak hyW (le_refl D) hv hSupport d a hd₁ hd₂ hd hValue hPair
  rw [(newtonCenterGram_fderiv_integrals L hw hwC (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one hℓ hθ hθ₁ hθR hθ' hθ'₁
    (newtonPoint y) (newtonPoint v) (newtonPoint v)).1]
  calc
    _ ≤ (G * M * D + K * (J * M) * D) * Real.sqrt u * normAmp v := by
      simpa only [newtonCenterGramDeriv_apply, centerPair_apply, d, a] using hInt
    _ = (G + K * J) * M * D * Real.sqrt u * normAmp v := by ring
    _ ≤ ((G + K) * J) * M * D * Real.sqrt u * normAmp v := by
      have hPrice : G + K * J ≤ (G + K) * J := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right hG.le hJ) le_rfl
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice hM) hD)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end QG.Scalar.Laboratory
