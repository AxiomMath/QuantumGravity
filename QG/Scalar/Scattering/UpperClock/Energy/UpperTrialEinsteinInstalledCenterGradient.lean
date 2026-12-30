import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

/-! The physical strong gradient of the actual installed Einstein center mass. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair centerPair_apply intensity localDensity
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private localizeGradient from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
open private strongNorm chart_to_strongNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace
private local instance : CompleteSpace E := freeSpace_closed.completeSpace_coe
private local instance : NormedAddCommGroup (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

private theorem continuous_varying_act (T : Space3 → E →L[ℝ] E) (q : Space3 → E) {K : ℝ} (hK : 1 ≤ K)
    (hT : ∀ b, ‖T b‖ ≤ K) (hc : ∀ x, Continuous (fun b => T b x)) (hq : Continuous q) :
    Continuous (fun b => T b (q b)) := by
  apply Metric.continuous_iff.mpr
  intro b ε hε
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.mp hq b (ε / 2 / K) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuous_iff.mp (hc (q b)) b (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro a ha
  have hs : dist (T a (q a)) (T a (q b)) ≤ K * dist (q a) (q b) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((T a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT a) (norm_nonneg _))
  have hm₁ := hs.trans_lt (mul_lt_mul_of_pos_left (h₁ a (ha.trans_le (min_le_left _ _))) hK₀)
  have hm₂ := h₂ a (ha.trans_le (min_le_right _ _))
  rw [mul_comm K, div_mul_cancel₀ _ hK₀.ne'] at hm₁
  exact (dist_triangle _ (T a (q b)) _).trans_lt ((add_lt_add hm₁ hm₂).trans_eq (by ring))

/-- Weighted strong bound for the literal center gradient when the
first and second translated-window derivatives have their uniform price.
The density, the exact derivative identity and the Bochner integrand
are all for the installed center mass. -/
theorem trialEinsteinInstalledCenterGradient_of_positionPrice (c : Constants)
    {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) (J₀ : ℝ) :
    ∃ K r C : ℝ, 1 ≤ K ∧ 0 < r ∧ 0 < C ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
        Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∀ (N : ℕ) {t β : ℝ} {y : Amp} (hy : X 2 y) (J : TrialEinsteinWindowPositionJets L hy),
          0 ≤ β → β ≤ t → K * t ≤ r → ‖trialStrongPoint hy‖ ≤ t →
          (∀ b, ‖J.first b‖ ≤ J₀ * ‖trialStrongPoint hy‖ ∧ ‖J.second b‖ ≤ J₀ * ‖trialStrongPoint hy‖) →
          ∃ P : TrialEinsteinCenterPullback L,
            Integrable (localizeGradient P c N β (trialStrongPoint hy)) ∧
            (∀ v, trialWeakPhasePair (trialEinsteinCenterGradient P c N β (trialStrongPoint hy)) v =
              fderiv ℝ (trialEinsteinCenterMass L c N β) (trialStrongPoint hy) v) ∧
            strongNorm (trialEinsteinCenterGradient P c N β (trialStrongPoint hy)) ≤ C * t ^ 6 ∧
            ∃ g : Amp, ∃ _hg : X 2 g, xNorm 2 g ≤ C * t ^ 6 ∧
              ∀ v : Amp, ∀ hv : X 2 v, 2 * (pairAmp g v).re =
                fderiv ℝ (trialEinsteinCenterMass L c N β) (trialStrongPoint hy) (trialStrongPoint hv) := by
  obtain ⟨K₀, hK₀, hInstalled⟩ := trialEinsteinInstalledGradientPullback hη hηc hη₀
  let K := max K₀ J₀
  have hK : 1 ≤ K := hK₀.trans (le_max_left _ _)
  have hKₙ : 0 ≤ K := zero_le_one.trans hK
  let D := ‖weakHilbert‖ ^ 2
  obtain ⟨r₁, C₁, hr₁, hC₁, hGradient⟩ := trialEinsteinCenterGradient_bound c hK
    (D := D) (by dsimp [D]; positivity)
  obtain ⟨r₂, C₂, hr₂, hC₂, hMultiplier⟩ := trialEinsteinDensity_positionBounds c
  obtain ⟨r₃, C₃, hr₃, hC₃, hDensity⟩ := trialEinsteinDensity_bounds c
  let r := min r₁ (min r₂ r₃)
  let C := (‖phaseEquiv.symm.toContinuousLinearMap‖ + Real.sqrt (Fintype.card Component) + 1) * C₁
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨K, r, C, hK, lt_min hr₁ (lt_min hr₂ hr₃), hC, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ N t β y hy J hβ hβt hr hxt hJ
  obtain ⟨P, hP, hPull, hAdjCont⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  let x := trialStrongPoint hy
  let q (b : Space3) := L.localize b x
  let F (b : Space3) := trialEinsteinDensity c N β (q b)
  have ht := hβ.trans hβt
  have hβKt := hβt.trans (le_mul_of_one_le_left ht hK)
  have hK₀K : K₀ ≤ K := le_max_left _ _
  have hKStrong b := (hP b).1.trans hK₀K
  have hKAdj b := (hP b).2.trans hK₀K
  have hWin (b : Space3) : ‖q b‖ ≤ K*t ∧ ‖J.first b‖ ≤ K*t ∧ ‖J.second b‖ ≤ K*t := by
    refine ⟨(ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul (hKStrong b) hxt (norm_nonneg _) hKₙ), ?_, ?_⟩
    · exact (hJ b).1.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hxt hKₙ))
    · exact (hJ b).2.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hxt hKₙ))
  have hF : trialEinsteinMultiplierBound F (C₂ * (K*t)^5) :=
    hMultiplier N (K*t) β q J.first J.second hβ hβKt (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
      J.first_rule J.second_rule hWin
  have hU := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR
  have hQ := trialEinsteinInstalledLocalizer_continuous L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  have hWave (u v : E) := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR u v
  have hWaveStrong (u v : E) : (∫ b, ‖L.wave b u‖ * ‖L.wave b v‖) ≤ D * ‖u‖ * ‖v‖ := by
    refine (hWave u v).2.trans ?_
    exact (mul_le_mul (weakHilbert.le_opNorm u) (weakHilbert.le_opNorm v) (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp [D]; ring)
  have hDerivative (v : E) : fderiv ℝ (trialEinsteinCenterMass L c N β) x v =
      ∫ b, trialEinsteinCenterDeriv L c N β x b v :=
    (trialEinsteinCenterMass_fderiv_of_centerContractions L c N β hKStrong
      (fun u v => (hWave u v).1) hWaveStrong
      (fun n _ u => (trialEinsteinCenterTerm_continuous L c hU hQ n u).aestronglyMeasurable)
      (fun u => (trialEinsteinCenterBias_continuous L hU hQ β u).aestronglyMeasurable) x v v).1
  have hIntensity : Integrable (fun b => intensity (L.wave b) x) := by
    simpa only [intensity, pow_two] using (hWave x x).1
  have hTotal : (∫ b, intensity (L.wave b) x) ≤ D * t^2 := by
    simp only [intensity, pow_two]
    refine (hWaveStrong x x).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul hxt hxt (norm_nonneg _) ht) (show 0 ≤ D from sq_nonneg _)
  have hDG : Continuous (trialEinsteinDensityGradient c N β) := continuous_iff_continuousAt.mpr
    (fun z => (trialEinsteinDensityGradient_hasFDerivAt c N β z).continuousAt)
  have hCont : Continuous (localizeGradient P c N β x) :=
    ((hU x).norm.pow 2).smul (continuous_varying_act P.localizeAdjoint _ hK hKAdj hAdjCont (hDG.comp (hQ x)))
  let A₀ := K * C₃ * (K*t)^4
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hLocal : Integrable (localizeGradient P c N β x) := by
    refine (hIntensity.const_mul A₀).mono' hCont.aestronglyMeasurable (Eventually.of_forall fun b => ?_)
    have hB := (hDensity N (K*t) β (q b) hβ hβKt (hWin b).1
      (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))).2.1
    change ‖intensity (L.wave b) x • P.localizeAdjoint b (trialEinsteinDensityGradient c N β (q b))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (((P.localizeAdjoint b).le_opNorm _).trans
      ((mul_le_mul (hKAdj b) hB (norm_nonneg _) hKₙ).trans_eq (by dsimp [A₀]; ring))) (sq_nonneg _)
  have hW (v : E) : Integrable (fun b => localDensity c N β (L.localize b) x * centerPair (L.wave b) x v) := by
    let Cw := 2 * (C₂ * (K*t)^5)
    refine ((hWave x v).1.const_mul Cw).mono' ?_ (Eventually.of_forall fun b => ?_)
    · simp only [localDensity, centerPair_apply]
      exact (hF.1.continuous.mul (continuous_const.mul ((hU x).inner (hU v)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, centerPair_apply, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact (mul_le_mul (hF.2.2 b).1 (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
        (by positivity) (by positivity)).trans_eq (by dsimp [Cw]; ring)
  have hPair (v : E) := trialEinsteinCenterGradient_pair P c N β x v (hDerivative v) ⟨_, hF⟩ (hW v) hLocal
  have hBound := hGradient P N hy J hβ hβt (hr.trans (min_le_left _ _)) hxt hWin hKAdj
    (fun f B hB => ((hPull f B hB x).1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK₀K ((abs_nonneg _).trans (hB.2.2 0).1)) (norm_nonneg _)))
    hIntensity hTotal hCont.aestronglyMeasurable
  obtain ⟨g, hg, hNorm, hgPair⟩ := trialEinsteinCenterGradient_realize P c N β x
  refine ⟨P, hLocal, hPair, ?_, g, hg, ?_, ?_⟩
  · refine ((chart_to_strongNorm _).trans (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))).trans ?_
    dsimp only [C]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
    apply mul_le_mul_of_nonneg_right _ hC₁.le
    linarith [Real.sqrt_nonneg (Fintype.card Component)]
  · refine (hNorm.trans (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _))).trans ?_
    dsimp only [C]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
    apply mul_le_mul_of_nonneg_right _ hC₁.le
    linarith [norm_nonneg phaseEquiv.symm.toContinuousLinearMap]
  · intro v hv
    exact (hgPair v hv).symm.trans (hPair (trialStrongPoint hv))

end QG.Scalar.Scattering
