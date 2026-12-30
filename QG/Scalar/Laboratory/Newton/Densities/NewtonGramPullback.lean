import QG.Scalar.Laboratory.Newton.Densities.NewtonGramGradient
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramPosition
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterGradient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionJetPrices

/-! Uniform control of the two physical terms of the integrated removal Gram gradient. -/

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private gramLocalGradient from QG.Scalar.Laboratory.Newton.Densities.NewtonGramGradient
open private weakHilbert weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private continuous_varying_act from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterGradient

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

private abbrev GramPhase := ↥freeSpace
private local instance : CompleteSpace GramPhase := freeSpace_closed.completeSpace_coe
private local instance : NormedAddCommGroup (Space3 →L[ℝ] GramPhase) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] GramPhase) :=
  ContinuousLinearMap.toNormedSpace

/-- The integrated removal Gram has a physical gradient with a uniform
quintic strong bound once the installed position jets are available. -/
theorem newton_center_gram_gradient {η : Space3 → ℝ}
    (hη : ContDiff ℝ 4 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ closedBall (0 : Space3) R, θ k = 0) → Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
          {t : ℝ} {y : Amp} (hy : X 2 y), TrialEinsteinWindowPositionJets L hy →
          ‖trialStrongPoint hy‖ ≤ t →
          let x := trialStrongPoint hy
          ∃ g : GramPhase, HasFDerivAt (newtonCenterGram L hw hwC) (trialWeakPhasePair g) x ∧
            ‖g‖ ≤ C * M * t ^ 5 := by
  have hη₂ : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  obtain ⟨K₀, hK₀, hInstalled⟩ := trialEinsteinInstalledGradientPullback hη₂ hηc hη₀
  obtain ⟨J₀, _, hPrices⟩ := trialEinsteinInstalledPositionJetPrices hη hηc
  obtain ⟨B, hB, hPosition⟩ := newtonGramDensity_positionBounds
  obtain ⟨D, hD, hDensity⟩ := newtonGramDensity_bounds
  let K := max K₀ J₀
  let C := K ^ 5 * B + K ^ 4 * D * ‖weakHilbert‖ ^ 2
  have hK : 1 ≤ K := hK₀.trans (le_max_left _ _)
  have hKpos := zero_lt_one.trans_le hK
  have hK₀K : K₀ ≤ K := le_max_left _ _
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ w M hw hwC t y hy J hx x
  obtain ⟨P, hOp, hPull, hAdjCont⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  have ht : 0 ≤ t := (norm_nonneg _).trans hx
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have hAdj (b : Space3) : ‖P.localizeAdjoint b‖ ≤ K := (hOp b).2.trans hK₀K
  have hWindow (b : Space3) : ‖L.localize b x‖ ≤ K * t ∧
      ‖J.first b‖ ≤ K * t ∧ ‖J.second b‖ ≤ K * t := by
    have hJet := hPrices L hA hθ hθ₁ hθR hθ' hθ'₁ hy J b
    have hJ : J₀ * ‖x‖ ≤ K * t :=
      mul_le_mul (le_max_right _ _) hx (norm_nonneg _) hKpos.le
    exact ⟨((L.localize b).le_opNorm _).trans
      (mul_le_mul ((hOp b).1.trans hK₀K) hx (norm_nonneg _) hKpos.le),
      hJet.1.trans hJ, hJet.2.trans hJ⟩
  let f (b : Space3) := newtonGramDensity hw hwC (L.localize b x)
  have hf : trialEinsteinMultiplierBound f (B * M * (K * t) ^ 4) :=
    hPosition hw hwC (fun b => L.localize b x) J.first J.second J.first_rule J.second_rule hWindow
  have hWaveNorm : ‖P.wavePullback f x‖ ≤ K * (B * M * (K * t) ^ 4) * t :=
    ((hPull f _ hf x).1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hK₀K (by positivity)) hx (norm_nonneg _) (by positivity))
  have hWave := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR x x
  let I (b : Space3) := ‖L.wave b x‖ ^ 2
  have hI : Integrable I := by simpa only [I, pow_two] using hWave.1
  have hITotal : (∫ b, I b) ≤ ‖weakHilbert‖ ^ 2 * t ^ 2 := by
    have hxw : weakNorm x ≤ ‖weakHilbert‖ * t :=
      (weakHilbert.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    calc
      _ ≤ weakNorm x * weakNorm x := by simpa only [I, pow_two] using hWave.2
      _ ≤ (‖weakHilbert‖ * t) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul hxw hxw (weakNorm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow]
  have hWaveCont := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR x
  have hLocCont := trialEinsteinInstalledLocalizer_continuous L hη₂ hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x
  have hDensityCont : Continuous (newtonGramDensityGradient hw hwC) :=
    continuous_iff_continuousAt.mpr fun z =>
      (newtonGramDensityGradient_hasFDerivAt hw hwC z).continuousAt
  have hLocalCont : Continuous (gramLocalGradient hw hwC P x) :=
    (hWaveCont.norm.pow 2).smul
      (continuous_varying_act P.localizeAdjoint _ hK hAdj hAdjCont (hDensityCont.comp hLocCont))
  let H := K * (D * M * (K * t) ^ 3)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hDom : ∀ᵐ b ∂volume, ‖gramLocalGradient hw hwC P x b‖ ≤ H * I b := by
    refine Eventually.of_forall fun b => ?_
    have hb := (hDensity hw hwC (L.localize b x) (hWindow b).1).2.1
    rw [gramLocalGradient, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((P.localizeAdjoint b).le_opNorm _).trans (mul_le_mul (hAdj b) hb (norm_nonneg _) hKpos.le))
      (sq_nonneg _)
  let : SecondCountableTopologyEither Space3 GramPhase := secondCountableTopologyEither_of_left _ _
  have hLocal := (hI.const_mul H).mono' hLocalCont.aestronglyMeasurable hDom
  have hLocalNorm : ‖∫ b, gramLocalGradient hw hwC P x b‖ ≤
      H * (‖weakHilbert‖ ^ 2 * t ^ 2) := calc
    _ ≤ ∫ b, H * I b := norm_integral_le_of_norm_le (hI.const_mul H) hDom
    _ = H * ∫ b, I b := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hITotal hH
  refine ⟨newtonCenterGramGradient hw hwC P x,
    newtonCenterGramGradient_hasFDerivAt hw hwC P x hη₂ hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
      ⟨_, hf⟩ hLocal, ?_⟩
  calc
    _ ≤ ‖P.wavePullback f x‖ + ‖∫ b, gramLocalGradient hw hwC P x b‖ := norm_add_le _ _
    _ ≤ K * (B * M * (K * t) ^ 4) * t + H * (‖weakHilbert‖ ^ 2 * t ^ 2) :=
      add_le_add hWaveNorm hLocalNorm
    _ = C * M * t ^ 5 := by dsimp only [C, H]; ring

end QG.Scalar.Laboratory
