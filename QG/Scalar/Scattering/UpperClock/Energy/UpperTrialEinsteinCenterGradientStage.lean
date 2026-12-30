import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterGradient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionJetPrices
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterMass

/-! Source-specific scalar-stage forms of the installed physical gradient. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair centerPair_apply intensity localDensity
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private localizeGradient from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
open private strongNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- Order-six weighted Fourier bound for the gradient of the installed
mass, with the first and second position-jet prices discharged by the
chosen smooth window. -/
theorem trialEinsteinInstalledCenterGradient (c : Constants)
    {η : Space3 → ℝ} (hη : ContDiff ℝ 4 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ K r C : ℝ, 1 ≤ K ∧ 0 < r ∧ 0 < C ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
        Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∀ (N : ℕ) {t β : ℝ} {y : Amp} (hy : X 2 y), TrialEinsteinWindowPositionJets L hy →
          0 ≤ β → β ≤ t → K * t ≤ r → ‖trialStrongPoint hy‖ ≤ t →
          ∃ P : TrialEinsteinCenterPullback L,
            Integrable (localizeGradient P c N β (trialStrongPoint hy)) ∧
            (∀ v, trialWeakPhasePair (trialEinsteinCenterGradient P c N β (trialStrongPoint hy)) v =
              fderiv ℝ (trialEinsteinCenterMass L c N β) (trialStrongPoint hy) v) ∧
            strongNorm (trialEinsteinCenterGradient P c N β (trialStrongPoint hy)) ≤ C * t ^ 6 ∧
            ∃ g : Amp, ∃ _hg : X 2 g, xNorm 2 g ≤ C * t ^ 6 ∧
              ∀ v : Amp, ∀ hv : X 2 v, 2 * (pairAmp g v).re =
                fderiv ℝ (trialEinsteinCenterMass L c N β) (trialStrongPoint hy) (trialStrongPoint hv) := by
  have hη₂ : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  obtain ⟨J₀, _, hJet⟩ := trialEinsteinInstalledPositionJetPrices hη hηc
  obtain ⟨K, r, C, hK, hr, hC, hGrad⟩ := trialEinsteinInstalledCenterGradient_of_positionPrice c hη₂ hηc hη₀ J₀
  refine ⟨K, r, C, hK, hr, hC, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ N t β y hy J hβ hβt ht hx
  exact hGrad L hA hθ hθ₁ hθR hθ' hθ'₁ N hy J hβ hβt ht hx (hJet L hA hθ hθ₁ hθR hθ' hθ'₁ hy J)

/-- The literal (j^4) localized mass satisfies the value cap used by the
ordered cone stage. The physical gradient has the manuscript's (a^3)
price on the same (10\sqrt a) ball. -/
theorem trialEinsteinInstalledStageMassGradient (c : Constants)
    {η : Space3 → ℝ} (hη : ContDiff ℝ 4 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ K r C : ℝ, 1 ≤ K ∧ 0 < r ∧ 0 < C ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
        Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∀ {a : ℝ}, 0 < a → K * (10 * Real.sqrt a) ≤ r → ∀ (j N : ℕ), N+2 = j^4 →
        ∀ {y : Amp} (hy : X 2 y), xNorm 2 y ≤ 10 * Real.sqrt a → TrialEinsteinWindowPositionJets L hy →
          |trialEinsteinLocalizedMass c R a j
              (fun b => ∑ d : Component,
                ‖(trialFourierScale : ℂ) * ∫ k, cis ⟪b,k⟫_ℝ * ((θ k : ℂ) * y k d)‖ ^ 2)
              (fun b => trialLocalizedWave (fun s => η (A⁻¹ • s)) θ θ' b y)| ≤ C * a ^ (7 / 2 : ℝ) ∧
          ∃ g : Amp, ∃ _hg : X 2 g, xNorm 2 g ≤ C*a^3 ∧
            ∀ v : Amp, ∀ hv : X 2 v, 2 * (pairAmp g v).re =
              fderiv ℝ (trialEinsteinCenterMass L c N (trialOrderedStageBeta a j))
                (trialStrongPoint hy) (trialStrongPoint hv) := by
  obtain ⟨K₁, r₁, C₁, hK₁, hr₁, hC₁, hVal⟩ := trialEinsteinInstalledCenterMass_bound c
    (hη.of_le (by norm_num)) hηc hη₀
  obtain ⟨K₂, r₂, C₂, hK₂, hr₂, hC₂, hGrad⟩ := trialEinsteinInstalledCenterGradient c hη hηc hη₀
  let K := max K₁ K₂
  let r := min r₁ r₂
  let C := max (C₁ * 10^7) (C₂ * 10^6)
  refine ⟨K, r, C, hK₁.trans (le_max_left _ _), lt_min hr₁ hr₂,
    (mul_pos hC₁ (by norm_num)).trans_le (le_max_left _ _), ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ a ha har j N hN y hy hY J
  let t := 10 * Real.sqrt a
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hβ : 0 ≤ trialOrderedStageBeta a j := by unfold trialOrderedStageBeta; positivity
  have hβt : trialOrderedStageBeta a j ≤ t := by
    unfold trialOrderedStageBeta
    have hexp : Real.exp (-(j : ℝ) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg j)) (by norm_num))
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num))
  have hx : ‖trialStrongPoint hy‖ ≤ t := (coordinates_norm_le_xNorm hy).trans hY
  have ht₁ : K₁*t ≤ r₁ := (mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans (har.trans (min_le_left _ _))
  have ht₂ : K₂*t ≤ r₂ := (mul_le_mul_of_nonneg_right (le_max_right _ _) ht).trans (har.trans (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · rw [← trialEinsteinCenterMass_physical L c a j N hN hy]
    refine (hVal L hA hθ hθ₁ hθR hθ' hθ'₁ N (trialStrongPoint hy) hβ hβt ht₁ hx).trans ?_
    have hp : (Real.sqrt a)^7 = a ^ (7 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [show C₁*t^7 = (C₁*10^7)*(Real.sqrt a)^7 by dsimp [t]; ring, hp]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha.le _)
  · obtain ⟨_, _, _, _, g, hg, hNg, hPair⟩ := hGrad L hA hθ hθ₁ hθR hθ' hθ'₁ N hy J hβ hβt ht₂ hx
    refine ⟨g, hg, hNg.trans ?_, hPair⟩
    have hp : (Real.sqrt a)^6 = a^3 := by rw [show (6 : ℕ) = 2*3 by norm_num, pow_mul, Real.sq_sqrt ha.le]
    rw [show C₂*t^6 = (C₂*10^6)*(Real.sqrt a)^6 by dsimp [t]; ring, hp]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ha.le _)

end QG.Scalar.Scattering
