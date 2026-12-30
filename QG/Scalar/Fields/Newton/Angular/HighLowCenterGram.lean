import QG.Scalar.Fields.Newton.Angular.HighLowCenter
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramIntegral
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramLocalTest

/-! Low-frequency control of the integrated Gram derivative at a prescribed weak radius. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Geometry.Dirichlet QG.Scalar.Laboratory
open private gramWeight from QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity
open private realMultiplier realMultiplier_norm_le realMultiplier_symmetric from
  QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private strongFree weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_nonneg weakPair_abs symmetric_weakNorm from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private positionBump_abs_le_one positionBump_compactSupport from
  QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem high_low_gram_pair : ∃ C > (0 : ℝ),
    ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ} (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
    1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
    (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
    Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
    ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
    {u d : ℝ}, u ∈ Ioc (0 : ℝ) 1 →
    ∀ {y v : Amp}, X 2 y → Amplitude (weightAmp newtonInverseFrequency y) → X 2 v →
    (∀ k : Space3, u ≤ ‖k‖ → v k = 0) → ∀ b : Space3,
    let z := L.localize b (newtonPoint y)
    weakNorm z ≤ d →
      |trialWeakPhasePair (newtonGramDensityGradient hw hwC z) (L.localize b (newtonPoint v))| ≤
        C * M * d ^ 2 * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v := by
  obtain ⟨K, hK, hLocalizer⟩ := newton_test_localizer
  refine ⟨8 * K ^ 2, mul_pos (by norm_num) (pow_pos hK 2), ?_⟩
  intro θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ w M hw hwC u d hu y v hy hyW hv hSupport b z hz
  let A := realMultiplier hw hwC
  let q := L.localize b (newtonPoint v)
  let P := 4 * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * (K * (K * normAmp v))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have hWeakSq : weakNorm z ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (weakNorm_nonneg z) hz 2
  have hFree₀ : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; exact sq_nonneg _
  have hFree : strongFree z ≤ d ^ 2 := by rwa [strongFree_weakNorm]
  have hAz : weakNorm (A z) ≤ M * weakNorm z :=
    symmetric_weakNorm A hM (realMultiplier_norm_le hw hwC) (realMultiplier_symmetric hw hwC) z
  have hWeight : |gramWeight hw hwC z| ≤ M * d ^ 2 := by
    rw [gramWeight, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    calc
      _ ≤ (2 : ℝ)⁻¹ * (2 * (weakNorm (A z) * weakNorm z)) :=
        mul_le_mul_of_nonneg_left (weakPair_abs _ _) (by norm_num)
      _ = weakNorm (A z) * weakNorm z := by ring
      _ ≤ (M * weakNorm z) * weakNorm z := mul_le_mul_of_nonneg_right hAz (weakNorm_nonneg _)
      _ = M * weakNorm z ^ 2 := by ring
      _ ≤ M * d ^ 2 := mul_le_mul_of_nonneg_left hWeakSq hM
  obtain ⟨hLow, hAdjoint⟩ := hLocalizer L hℓ hθ hθ₁ hθR hθ' hθ'₁ hu b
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
  change |trialWeakPhasePair (newtonGramDensityGradient hw hwC z) q| ≤ _
  simp only [newtonGramDensityGradient, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  calc
    _ ≤ strongFree z * |trialWeakPhasePair (A z) q| + |gramWeight hw hwC z| * |trialWeakPhasePair z q| := by
      simpa only [abs_mul, abs_of_nonneg hFree₀] using
        abs_add_le (strongFree z * trialWeakPhasePair (A z) q) (gramWeight hw hwC z * trialWeakPhasePair z q)
    _ ≤ d ^ 2 * (M * P) + (M * d ^ 2) * P := add_le_add
      (mul_le_mul hFree hWeighted (abs_nonneg _) (sq_nonneg _))
      (mul_le_mul hWeight hPlain (abs_nonneg _) (mul_nonneg hM (sq_nonneg _)))
    _ = _ := by dsimp only [P]; ring

/-- The integrated Gram derivative keeps two powers of the weak radius from
the local pair and two from the intensity, with the same low-frequency gain. -/
theorem high_low_center_gram : ∃ C > (0 : ℝ),
    ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ} (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
    1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
    (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
    Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
    ∀ {J u d : ℝ}, 0 < J → u ∈ Ioc (0 : ℝ) 1 → 0 < d → ∀ {y v : Amp}, X 2 y →
      weakNorm (newtonPoint y) ≤ d → Amplitude (weightAmp newtonInverseFrequency y) →
      X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) → (∀ b, weakNorm (L.localize b (newtonPoint y)) ≤ d) →
    ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M),
    let f := fun b => newtonGramDensity hw hwC (L.localize b (newtonPoint y))
    let B := J * M * d ^ 4
    Differentiable ℝ f → Differentiable ℝ (fderiv ℝ f) →
    (∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * ℓ⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * (ℓ⁻¹)^2) →
    (∀ b, |f b| ≤ B / d * weakNorm (L.localize b (newtonPoint y))) →
    |fderiv ℝ (newtonCenterGram L hw hwC) (newtonPoint y) (newtonPoint v)| ≤
      C * (1 + J) * M * d ^ 4 * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v := by
  obtain ⟨K, hK, hCenter⟩ := high_low_center
  obtain ⟨G, hG, hLocal⟩ := high_low_gram_pair
  refine ⟨G + K, add_pos hG hK, ?_⟩
  intro θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ J u d hJ hu hd y v hy hyWeak hyW hv hSupport hz
    w M hw hwC f B hf₁ hf₂ hJet hDensity
  let D := normAmp (weightAmp newtonInverseFrequency y)
  let a := fun b => trialWeakPhasePair (newtonGramDensityGradient hw hwC (L.localize b (newtonPoint y)))
    (L.localize b (newtonPoint v))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hJ.le hM) (pow_nonneg hd.le _)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hPair (b : Space3) : |a b| ≤ (G * M * d ^ 2 * D) * Real.sqrt u * normAmp v :=
    hLocal L hℓ hθ hθ₁ hθR hθ' hθ'₁ hw hwC hu hy hyW hv hSupport b (hz b)
  have hInt := hCenter L hℓ hθ hθ₁ hθR hθ' hθ'₁ hB (by positivity)
    hu hd hy hyWeak hyW (le_refl D) hv hSupport f a hf₁ hf₂ hJet hDensity hPair
  rw [(newtonCenterGram_fderiv_integrals L hw hwC (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one hℓ hθ hθ₁ hθR hθ' hθ'₁
    (newtonPoint y) (newtonPoint v) (newtonPoint v)).1]
  calc
    _ ≤ (d ^ 2 * (G * M * d ^ 2 * D) + K * B * D) * Real.sqrt u * normAmp v := by
      simpa only [newtonCenterGramDeriv_apply, centerPair_apply, f, a] using hInt
    _ = (G + K * J) * M * d ^ 4 * D * Real.sqrt u * normAmp v := by dsimp only [B]; ring
    _ ≤ ((G + K) * (1 + J)) * M * d ^ 4 * D * Real.sqrt u * normAmp v := by
      have hPrice : G + K * J ≤ (G + K) * (1 + J) := by
        nlinarith only [hK.le, mul_nonneg hG.le hJ.le]
      have hvNorm : 0 ≤ normAmp v := Real.sqrt_nonneg _
      gcongr

end QG.Scalar.Fields
