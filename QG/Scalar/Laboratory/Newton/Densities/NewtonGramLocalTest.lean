import QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestLocalizer
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestMultiplier

/-! The value and the low-frequency derivative of the installed local Gram density. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Geometry.Dirichlet
open private gramWeight from QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity
open private realMultiplier realMultiplier_norm_le realMultiplier_symmetric from
  QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private strongFree weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_nonneg weakPair_abs symmetric_weakNorm from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Moving the real weight and the localizer onto the low test controls the
Gram derivative by the square root of the test cutoff. At weak norm at most
one, the Gram value is bounded by the localized weak norm. -/
theorem newton_gram_local_test : ∃ C > (0 : ℝ),
    ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ} (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
    1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
    (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
    Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
    ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
    {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 →
    ∀ {y v : Amp}, X 2 y → Amplitude (weightAmp newtonInverseFrequency y) → X 2 v →
    (∀ k : Space3, u ≤ ‖k‖ → v k = 0) → ∀ b : Space3,
    let z := L.localize b (newtonPoint y)
    weakNorm z ≤ 1 → |newtonGramDensity hw hwC z| ≤ M * weakNorm z ∧
      |trialWeakPhasePair (newtonGramDensityGradient hw hwC z) (L.localize b (newtonPoint v))| ≤
        C * M * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v := by
  obtain ⟨K, hK, hLocalizer⟩ := newton_test_localizer
  refine ⟨8 * K ^ 2, mul_pos (by norm_num) (pow_pos hK 2), ?_⟩
  intro θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ w M hw hwC u hu y v hy hyW hv hSupport b z hz
  let A := realMultiplier hw hwC
  let q := L.localize b (newtonPoint v)
  let P := 4 * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * (K * (K * normAmp v))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have hFree₀ : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; exact sq_nonneg _
  have hFree₁ : strongFree z ≤ 1 := by
    rw [strongFree_weakNorm]
    simpa only [one_pow] using pow_le_pow_left₀ (weakNorm_nonneg z) hz 2
  have hAz : weakNorm (A z) ≤ M * weakNorm z :=
    symmetric_weakNorm A hM (realMultiplier_norm_le hw hwC) (realMultiplier_symmetric hw hwC) z
  have hWeight : |gramWeight hw hwC z| ≤ M * weakNorm z := by
    rw [gramWeight, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    calc
      _ ≤ (2 : ℝ)⁻¹ * (2 * (weakNorm (A z) * weakNorm z)) :=
        mul_le_mul_of_nonneg_left (weakPair_abs _ _) (by norm_num)
      _ = weakNorm (A z) * weakNorm z := by ring
      _ ≤ weakNorm (A z) := mul_le_of_le_one_right (weakNorm_nonneg _) hz
      _ ≤ M * weakNorm z := hAz
  constructor
  · rw [newtonGramDensity, abs_mul, abs_of_nonneg hFree₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hFree₁).trans hWeight
  · obtain ⟨hLow, hAdjoint⟩ := hLocalizer L hℓ hθ hθ₁ hθR hθ' hθ'₁ hu b
    have hq : NewtonTestBound u (max u ℓ⁻¹) (K * normAmp v) q := hLow hv hSupport
    obtain ⟨g, hg, hgTest⟩ := hAdjoint hq
    obtain ⟨gW, hgW, hgWTest⟩ := hAdjoint (hq.multiplier hw hwC)
    have hS : max u ℓ⁻¹ ≤ 1 := max_le hu.2 (inv_le_one_of_one_le₀ hℓ)
    have hPlain : |trialWeakPhasePair z q| ≤ P := by
      rw [hg (newtonPoint y)]
      exact hgTest.pair hu.1 (le_max_left _ _) hS hy hyW
    have hWeighted : |trialWeakPhasePair (A z) q| ≤ M * P := by
      rw [realMultiplier_symmetric hw hwC z q, weakPair_symmetric (A q) z, hgW (newtonPoint y)]
      exact (hgWTest.pair hu.1 (le_max_left _ _) hS hy hyW).trans_eq (by dsimp only [P]; ring)
    have hWeightM : |gramWeight hw hwC z| ≤ M := hWeight.trans (mul_le_of_le_one_right hM hz)
    change |trialWeakPhasePair (newtonGramDensityGradient hw hwC z) q| ≤ _
    simp only [newtonGramDensityGradient, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    calc
      _ ≤ strongFree z * |trialWeakPhasePair (A z) q| + |gramWeight hw hwC z| * |trialWeakPhasePair z q| := by
        simpa only [abs_mul, abs_of_nonneg hFree₀] using
          abs_add_le (strongFree z * trialWeakPhasePair (A z) q) (gramWeight hw hwC z * trialWeakPhasePair z q)
      _ ≤ M * P + M * P := add_le_add
        ((mul_le_of_le_one_left (abs_nonneg _) hFree₁).trans hWeighted)
        ((mul_le_mul_of_nonneg_right hWeightM (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hPlain hM))
      _ = _ := by dsimp only [P]; ring

end QG.Scalar.Laboratory
