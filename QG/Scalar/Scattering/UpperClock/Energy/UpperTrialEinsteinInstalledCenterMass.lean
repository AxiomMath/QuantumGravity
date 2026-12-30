import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian

/-! Uniform value budget of the literal installed Einstein center mass. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private intensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- The installed phase-chart mass itself has its uniform order-seven
bound. The stage application uses the same (L^2) center intensity. -/
theorem trialEinsteinInstalledCenterMass_bound (c : Constants)
    {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ K r C : ℝ, 1 ≤ K ∧ 0 < r ∧ 0 < C ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
        Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∀ (N : ℕ) {t β : ℝ} (x : E),
          0 ≤ β → β ≤ t → K*t ≤ r → ‖x‖ ≤ t → |trialEinsteinCenterMass L c N β x| ≤ C*t^7 := by
  obtain ⟨K, hK, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨r, B, hr, hB, hDensity⟩ := trialEinsteinDensity_bounds c
  let D := ‖weakHilbert‖ ^ 2
  let C := (1 + D) * B * K^5
  have hK₀ := zero_le_one.trans hK
  refine ⟨K, r, C, hK, hr, by dsimp [C, D]; positivity, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ N t β x hβ hβt htR hxt
  obtain ⟨_, hL⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  have ht := hβ.trans hβt
  let F (b : Space3) := trialEinsteinCenterIntegrand L c N β x b
  let Q := B*(K*t)^5
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hP (b : Space3) : ‖L.localize b x‖ ≤ K*t :=
    ((L.localize b).le_opNorm x).trans (mul_le_mul (hL b).1 hxt (norm_nonneg _) hK₀)
  have hWave := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR x x
  have hIntensity : Integrable (fun b => intensity (L.wave b) x) := by
    simpa only [intensity, pow_two] using hWave.1
  have hTotal : (∫ b, intensity (L.wave b) x) ≤ D*t^2 := by
    simp only [intensity, pow_two]
    refine hWave.2.trans ?_
    have hx : weakNorm x ≤ ‖weakHilbert‖ * t :=
      (weakHilbert.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxt (norm_nonneg _))
    exact (mul_le_mul hx hx (norm_nonneg _) (by positivity)).trans_eq (by dsimp [D]; ring)
  have hPt (b : Space3) : ‖F b‖ ≤ Q * intensity (L.wave b) x := by
    have h := (hDensity N (K*t) β (L.localize b x) hβ (hβt.trans (le_mul_of_one_le_left ht hK)) (hP b) htR).1
    rw [Real.norm_eq_abs]
    change |intensity (L.wave b) x * trialEinsteinDensity c N β (L.localize b x)| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm Q]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hCont : Continuous F :=
    ((trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR x).norm.pow 2).mul
      ((continuous_iff_continuousAt.mpr (fun z => (trialEinsteinDensity_hasFDerivAt c N β z).continuousAt)).comp
        (trialEinsteinInstalledLocalizer_continuous L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x))
  have hI := (hIntensity.const_mul Q).mono' hCont.aestronglyMeasurable (Eventually.of_forall hPt)
  change |∫ b, F b| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ b, ‖F b‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ b, Q * intensity (L.wave b) x := integral_mono hI.norm (hIntensity.const_mul Q) hPt
    _ = Q * (∫ b, intensity (L.wave b) x) := integral_const_mul _ _
    _ ≤ Q * (D*t^2) := mul_le_mul_of_nonneg_left hTotal hQ
    _ = D * B * K^5 * t^7 := by dsimp [Q]; ring
    _ ≤ C*t^7 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB.le)
        (pow_nonneg hK₀ _)

end QG.Scalar.Scattering
