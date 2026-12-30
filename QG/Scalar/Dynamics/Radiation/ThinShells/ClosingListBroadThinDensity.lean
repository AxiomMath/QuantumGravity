import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensityBounds

/-! Uniform weak bounds for the two localized densities in the thin-interval estimate. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Scattering QG.Scalar.Laboratory
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs symmetric_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private remainder_bounds from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
open private gramWeight from QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity
open private realMultiplier realMultiplier_norm_le realMultiplier_symmetric
  from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier

set_option autoImplicit false

theorem broad_thin_density (c : Constants) : ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
    ∀ (z : ↥freeSpace), ‖z‖ ≤ r → weakNorm z ≤ 1 →
    (∀ (N : ℕ) {β : ℝ}, 0 ≤ β → β ≤ r →
      |trialEinsteinDensity c N β z| ≤ B * weakNorm z ∧
      weakNorm (trialEinsteinDensityGradient c N β z) ≤ B) ∧
    (∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M),
      |newtonGramDensity hw hwC z| ≤ B * M * weakNorm z ∧
      weakNorm (newtonGramDensityGradient hw hwC z) ≤ B * M) := by
  obtain ⟨rD, C, hrD, hC, density⟩ := trialEinsteinDensity_bounds c
  obtain ⟨rR, K, hrR, hK, remainder⟩ := remainder_bounds c
  obtain ⟨G, _, gram⟩ := newtonGramDensity_bounds
  let r : ℝ := min rD (min rR 1)
  let B : ℝ := max (K + 1) (max (‖weakHilbert‖ * C) (‖weakHilbert‖ * G))
  have hr : 0 < r := lt_min hrD (lt_min hrR zero_lt_one)
  have hrD' : r ≤ rD := min_le_left _ _
  have hrR' : r ≤ rR := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hBR : K + 1 ≤ B := le_max_left _ _
  have hBC : ‖weakHilbert‖ * C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBG : ‖weakHilbert‖ * G ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB1 : 1 ≤ B := (le_add_of_nonneg_left hK.le).trans hBR
  have hB : 0 < B := zero_lt_one.trans_le hB1
  refine ⟨r, B, hr, hB, ?_⟩
  intro z hz hwz
  have hz1 := hz.trans hr1
  have hFreeNonneg : 0 ≤ strongFree z := by
    rw [strongFree_weakNorm]
    exact sq_nonneg _
  have hFreeWeak : strongFree z ≤ weakNorm z := by
    rw [strongFree_weakNorm, pow_two]
    exact mul_le_of_le_one_right (weakNorm_nonneg _) hwz
  have hFreeOne := hFreeWeak.trans hwz
  constructor
  · intro N β hβ hβr
    have hCut : |remainderCut c N z| ≤ K :=
      (remainder N z (hz.trans hrR')).1.trans
        (mul_le_of_le_one_right hK.le (pow_le_one₀ (norm_nonneg _) hz1))
    have hBias : |β * strongFree z| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hβ hFreeNonneg)]
      exact (mul_le_of_le_one_right hβ hFreeOne).trans (hβr.trans hr1)
    have hValue : |remainderCut c N z + β * strongFree z| ≤ B :=
      ((abs_add_le _ _).trans (add_le_add hCut hBias)).trans hBR
    have hGrad : ‖trialEinsteinDensityGradient c N β z‖ ≤ C :=
      (density N r β z hβ hβr hz hrD').2.1.trans
        (mul_le_of_le_one_right hC.le (pow_le_one₀ hr.le hr1))
    constructor
    · rw [trialEinsteinDensity, abs_mul, abs_of_nonneg hFreeNonneg, mul_comm]
      exact mul_le_mul hValue hFreeWeak hFreeNonneg hB.le
    · exact (weakHilbert.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hGrad weakHilbert.opNorm_nonneg).trans hBC)
  · intro w M hw hwC
    let A := realMultiplier hw hwC
    have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
    have hAz : weakNorm (A z) ≤ M * weakNorm z :=
      symmetric_weakNorm A hM (realMultiplier_norm_le hw hwC) (realMultiplier_symmetric hw hwC) z
    have hWeight : |gramWeight hw hwC z| ≤ M * weakNorm z := by
      rw [gramWeight, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
      calc
        _ ≤ (2 : ℝ)⁻¹ * (2 * (weakNorm (A z) * weakNorm z)) :=
          mul_le_mul_of_nonneg_left (weakPair_abs _ _) (by norm_num)
        _ = weakNorm (A z) * weakNorm z := by ring
        _ ≤ weakNorm (A z) := mul_le_of_le_one_right (weakNorm_nonneg _) hwz
        _ ≤ _ := hAz
    have hGrad : ‖newtonGramDensityGradient hw hwC z‖ ≤ G * M := by
      simpa only [one_pow, mul_one] using (gram hw hwC z hz1).2.1
    constructor
    · rw [newtonGramDensity, abs_mul, abs_of_nonneg hFreeNonneg]
      calc
        _ ≤ |gramWeight hw hwC z| := mul_le_of_le_one_left (abs_nonneg _) hFreeOne
        _ ≤ M * weakNorm z := hWeight
        _ ≤ B * M * weakNorm z :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM hB1) (weakNorm_nonneg _)
    · refine (weakHilbert.le_opNorm _).trans ?_
      calc
        _ ≤ ‖weakHilbert‖ * (G * M) := mul_le_mul_of_nonneg_left hGrad weakHilbert.opNorm_nonneg
        _ = (‖weakHilbert‖ * G) * M := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hBG hM

end QG.Scalar.Dynamics.Radiation
