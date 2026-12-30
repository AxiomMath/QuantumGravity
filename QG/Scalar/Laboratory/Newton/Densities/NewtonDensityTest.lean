import QG.Scalar.Laboratory.Newton.Densities.NewtonTaperTest
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

/-! The biased Taylor density on the actual window. Its value retains
one weak factor for the center integral and its first variation gains
the square root of the support radius of the incoming test. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Geometry.Dirichlet
open Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut remainderGrad strongFree_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private remainder_bounds from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- Small localized data allow both estimates uniformly in the
trial, width, edge and lower frequency cutoff. -/
theorem newton_density_test (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
      let L := newtonEdgeOperators c F j hj hq ℓ hℓ
      ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → ∀ b : Space3,
        let z := L.localize b (newtonPoint y)
        let x := L.localize b (newtonPoint v)
        ‖z‖ ≤ r → weakNorm z ≤ 1 →
        |trialEinsteinDensity c (j^4-2) β z| ≤ C * weakNorm z ∧
        |trialWeakPhasePair (trialEinsteinDensityGradient c (j^4-2) β z) x| ≤
          C * (1 + normAmp (weightAmp newtonInverseFrequency y)) * Real.sqrt u * normAmp v := by
  obtain ⟨r,D,hr,hD,test⟩ := newton_taper_test c
  obtain ⟨t,B,ht,hB,bound⟩ := remainder_bounds c
  let C := max (B + 2) ((B + 2) * D)
  have hC : 0 < C := (show 0 < B + 2 by positivity).trans_le (le_max_left _ _)
  refine ⟨min r (min t 1), C, lt_min hr (lt_min ht zero_lt_one), hC, ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L u hu y v hy hw hv hs β hβ hβ₁ b z x hz hwz
  obtain ⟨hR,hZ⟩ := test F j hj hq ℓ hℓ hℓ₁ hu hy hw hv hs b (hz.trans (min_le_left _ _))
  obtain ⟨hzt,hz₁⟩ := le_min_iff.mp (hz.trans (min_le_right _ _))
  have hCut : |remainderCut c (j^4-2) z| ≤ B :=
    (bound _ z hzt).1.trans
      (mul_le_of_le_one_right hB.le (pow_le_one₀ (norm_nonneg _) hz₁))
  have he₀ : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; positivity
  have he : strongFree z ≤ weakNorm z := by
    rw [strongFree_weakNorm, pow_two]
    exact mul_le_of_le_one_right (weakNorm_nonneg _) hwz
  have he₁ := he.trans hwz
  have hsum (a : ℝ) (ha : 0 ≤ a) (ha₂ : a ≤ 2) :
      |remainderCut c (j^4-2) z + a * strongFree z| ≤ B + 2 := by
    refine (abs_add_le _ _).trans (add_le_add hCut ?_)
    rw [abs_of_nonneg (mul_nonneg ha he₀)]
    exact (mul_le_of_le_one_right ha he₁).trans ha₂
  constructor
  · rw [trialEinsteinDensity,abs_mul,abs_of_nonneg he₀,mul_comm]
    exact mul_le_mul ((hsum β hβ (by linarith)).trans (le_max_left _ _)) he he₀ hC.le
  · have hB₂ := hsum (2*β) (by positivity) (by linarith)
    have hCD : D ≤ C := (le_mul_of_one_le_left hD.le
      (show 1 ≤ B + 2 by linarith)).trans (le_max_right _ _)
    have hV : 0 ≤ normAmp v := Real.sqrt_nonneg _
    have hW : 0 ≤ normAmp (weightAmp newtonInverseFrequency y) := Real.sqrt_nonneg _
    rw [trialEinsteinDensityGradient,map_add,map_smul,map_smul,add_apply,
      smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg he₀]
    calc
      _ ≤ 1 * (D * Real.sqrt u * normAmp v) +
          (B+2) * (D * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v) :=
        add_le_add (mul_le_mul he₁ hR (abs_nonneg _) zero_le_one)
          (mul_le_mul hB₂ hZ (abs_nonneg _) (by positivity))
      _ = (D + ((B+2)*D) * normAmp (weightAmp newtonInverseFrequency y)) *
          Real.sqrt u * normAmp v := by ring
      _ ≤ (C + C * normAmp (weightAmp newtonInverseFrequency y)) * Real.sqrt u * normAmp v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (add_le_add hCD (mul_le_mul_of_nonneg_right (le_max_right _ _) hW))
          (Real.sqrt_nonneg _)) hV
      _ = _ := by ring

end QG.Scalar.Laboratory
