import QG.Scalar.Fields.Newton.Angular.HighWindowOperators
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassIncrements
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradientStage

/-! Uniform density and pullback estimates for the rescaled lower-edge windows. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private trialWeakPhasePair_left_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback
open private continuous_varying_act from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterGradient
open private localizeGradient from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
open private center_increments from QG.Scalar.Laboratory.Newton.Flow.NewtonMassIncrements

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace
private local instance : NormedAddCommGroup (Space3 →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

private theorem share_pull_adjoint_eq {θ θ' : Space3 → ℝ} {A R : ℝ}
    {T : TrialEinsteinCenterOperators trialPositionBump θ θ' A R}
    (P P₀ : TrialEinsteinCenterPullback T) :
    P.localizeAdjoint = P₀.localizeAdjoint := by
  funext b
  apply ContinuousLinearMap.ext
  intro x
  apply trialWeakPhasePair_left_injective
  intro v
  rw [P.localize_identity, P₀.localize_identity]

/-- The pulled localizer and its physical adjoint have uniform operator
bounds, and the adjoint acts continuously in the center on each fixed input. -/
theorem high_share_pull_bounds :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (c : Constants) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s), s ≤ ℓ →
        let T := highWindowOperators c trialProfiles j hj hq ℓ hℓ hs
        Nonempty (TrialEinsteinCenterPullback T) ∧ (∀ b, ‖T.localize b‖ ≤ K) ∧
          ∀ P : TrialEinsteinCenterPullback T,
            (∀ b, ‖P.localizeAdjoint b‖ ≤ K) ∧
              ∀ x : E, Continuous (fun b => P.localizeAdjoint b x) := by
  obtain ⟨K, hK, hInstalled⟩ := trialEinsteinInstalledGradientPullback
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  refine ⟨K, hK, ?_⟩
  intro c j hj q hq ℓ s hℓ hs hsℓ T
  obtain ⟨hθ, hθ₁, hθR, hθ', hθ'₁, _⟩ := high_window_taper_hypotheses c trialProfiles j hj hq hs
  obtain ⟨P₀, hOp, _, hCont⟩ := hInstalled T ((one_le_div hs).mpr hsℓ) hθ hθ₁ hθR hθ' hθ'₁
  refine ⟨⟨P₀⟩, fun b => (hOp b).1, ?_⟩
  intro P
  rw [share_pull_adjoint_eq P P₀]
  exact ⟨fun b => (hOp b).2, hCont⟩

private theorem share_pull_price_integrable (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s), s ≤ ℓ →
        let T := highWindowOperators c trialProfiles j hj hq ℓ hℓ hs
        ∀ (N : ℕ) {t β : ℝ} (u : E), 0 ≤ β → β ≤ t → t ≤ r → ‖u‖ ≤ t →
          trialEinsteinMultiplierBound (fun b => trialEinsteinDensity c N β (T.localize b u))
            (C * t ^ 5) ∧
          ∃ P : TrialEinsteinCenterPullback T, Integrable (localizeGradient P c N β u) volume ∧
            HasFDerivAt (trialEinsteinCenterMass T c N β)
              (trialWeakPhasePair (trialEinsteinCenterGradient P c N β u)) u := by
  obtain ⟨K₀, hK₀, hPull⟩ := high_share_pull_bounds
  obtain ⟨J₀, _, hPrices⟩ := trialEinsteinInstalledPositionJetPrices
    (trialPositionBump_contDiff 4) positionBump_compactSupport
  obtain ⟨rD, C, hrD, hC, hDensity⟩ := trialEinsteinDensity_positionBounds c
  obtain ⟨K_G, rG, _, hKG, hrG, _, hGradient⟩ := trialEinsteinInstalledCenterGradient c
    (trialPositionBump_contDiff 4) positionBump_compactSupport positionBump_abs_le_one
  let K := max K₀ J₀
  have hK : 1 ≤ K := hK₀.trans (le_max_left _ _)
  have hKpos := zero_lt_one.trans_le hK
  have hKGpos := zero_lt_one.trans_le hKG
  refine ⟨min (rD / K) (rG / K_G), C * K ^ 5,
    lt_min (div_pos hrD hKpos) (div_pos hrG hKGpos), mul_pos hC (pow_pos hKpos _), ?_⟩
  intro j hj q hq ℓ s hℓ hs hsℓ T N t β u hβ hβt ht hu
  have hWidth : 1 ≤ ℓ / s := (one_le_div hs).mpr hsℓ
  obtain ⟨hθ, hθ₁, hθR, hθ', hθ'₁, hθ'R⟩ := high_window_taper_hypotheses c trialProfiles j hj hq hs
  obtain ⟨y, hy, hyu⟩ := freeSpace_realize u.property
  have hEq : trialStrongPoint hy = u := Subtype.ext hyu
  subst u
  obtain ⟨J⟩ := newton_window_position_jets T (div_pos hℓ hs)
    (trialPositionBump_contDiff 3) positionBump_compactSupport hθ hθ₁ hθR hθ' hθ'₁ hθ'R hy
  have hβK : β ≤ K * t := hβt.trans (le_mul_of_one_le_left (hβ.trans hβt) hK)
  have htD : K * t ≤ rD := by
    rw [mul_comm K, ← le_div_iff₀ hKpos]
    exact ht.trans (min_le_left _ _)
  have htG : K_G * t ≤ rG := by
    rw [mul_comm K_G, ← le_div_iff₀ hKGpos]
    exact ht.trans (min_le_right _ _)
  obtain ⟨_, hLoc, _⟩ := hPull c j hj hq hℓ hs hsℓ
  have hJet := hPrices T hWidth hθ hθ₁ hθR hθ' hθ'₁ hy J
  have hWindow (b : Space3) :
      ‖T.localize b (trialStrongPoint hy)‖ ≤ K * t ∧
        ‖J.first b‖ ≤ K * t ∧ ‖J.second b‖ ≤ K * t := by
    have hJ : J₀ * ‖trialStrongPoint hy‖ ≤ K * t :=
      mul_le_mul (le_max_right _ _) hu (norm_nonneg _) hKpos.le
    exact ⟨((T.localize b).le_opNorm _).trans
      (mul_le_mul ((hLoc b).trans (le_max_left _ _)) hu (norm_nonneg _) hKpos.le),
      (hJet b).1.trans hJ, (hJet b).2.trans hJ⟩
  constructor
  · simpa only [mul_pow, ← mul_assoc] using
      hDensity N (K * t) β (fun b => T.localize b (trialStrongPoint hy)) J.first J.second
        hβ hβK htD J.first_rule J.second_rule hWindow
  · obtain ⟨P, hInt, hPair, _, _⟩ :=
      hGradient T hWidth hθ hθ₁ hθR hθ' hθ'₁ N hy J hβ hβt htG hu
    refine ⟨P, hInt, ?_⟩
    have hMass := center_increments T c β (trialPositionBump_contDiff 2)
      positionBump_compactSupport positionBump_abs_le_one hWidth hθ hθ₁ hθR hθ' hθ'₁
    rw [ContinuousLinearMap.ext hPair]
    exact (hMass.analyticAt N (trialStrongPoint hy)).differentiableAt.hasFDerivAt

/-- A radius and an order-five multiplier price work for all pulled windows
of rescaled width at least one. The actual mass derivative has a physical pullback. -/
theorem high_share_pull_price (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s), s ≤ ℓ →
        let T := highWindowOperators c trialProfiles j hj hq ℓ hℓ hs
        ∀ (N : ℕ) {t β : ℝ} (u : E), 0 ≤ β → β ≤ t → t ≤ r → ‖u‖ ≤ t →
          trialEinsteinMultiplierBound (fun b => trialEinsteinDensity c N β (T.localize b u))
            (C * t ^ 5) ∧
          ∃ P : TrialEinsteinCenterPullback T,
            HasFDerivAt (trialEinsteinCenterMass T c N β)
              (trialWeakPhasePair (trialEinsteinCenterGradient P c N β u)) u := by
  obtain ⟨r, C, hr, hC, hPrice⟩ := share_pull_price_integrable c
  refine ⟨r, C, hr, hC, ?_⟩
  intro j hj q hq ℓ s hℓ hs hsℓ T N t β u hβ hβt ht hu
  obtain ⟨hMult, P, _, hDeriv⟩ := hPrice j hj hq hℓ hs hsℓ N u hβ hβt ht hu
  exact ⟨hMult, P, hDeriv⟩

/-- On a uniform strong ball, the adjoint density gradient is measurable
and its wave-intensity-weighted form is integrable for every physical pullback. -/
theorem high_share_pull_integrable (c : Constants) :
    ∃ r > (0 : ℝ),
      ∀ (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s), s ≤ ℓ →
        let T := highWindowOperators c trialProfiles j hj hq ℓ hℓ hs
        ∀ (P : TrialEinsteinCenterPullback T) (N : ℕ) (β : ℝ) (u : E),
          0 ≤ β → β ≤ r → ‖u‖ ≤ r →
          AEStronglyMeasurable (fun b =>
            P.localizeAdjoint b (trialEinsteinDensityGradient c N β (T.localize b u))) volume ∧
          Integrable (localizeGradient P c N β u) volume := by
  obtain ⟨r, _, hr, _, hPrice⟩ := share_pull_price_integrable c
  obtain ⟨K, hK, hBounds⟩ := high_share_pull_bounds
  refine ⟨r, hr, ?_⟩
  intro j hj q hq ℓ s hℓ hs hsℓ T P N β u hβ hβr hur
  obtain ⟨_, P₀, hInt, _⟩ := hPrice j hj hq hℓ hs hsℓ N u hβ hβr le_rfl hur
  obtain ⟨_, _, hAdjAll⟩ := hBounds c j hj hq hℓ hs hsℓ
  obtain ⟨hAdj, hAdjCont⟩ := hAdjAll P
  obtain ⟨hθ, hθ₁, hθR, hθ', hθ'₁, _⟩ := high_window_taper_hypotheses c trialProfiles j hj hq hs
  have hLocalCont := trialEinsteinInstalledLocalizer_continuous T (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one ((one_le_div hs).mpr hsℓ)
    hθ hθ₁ hθR hθ' hθ'₁ u
  have hDensityCont : Continuous (trialEinsteinDensityGradient c N β) :=
    continuous_iff_continuousAt.mpr fun z =>
      (trialEinsteinDensityGradient_hasFDerivAt c N β z).continuousAt
  let : SecondCountableTopologyEither Space3 E := secondCountableTopologyEither_of_left _ _
  have hCont := continuous_varying_act P.localizeAdjoint _ hK hAdj hAdjCont
    (hDensityCont.comp hLocalCont)
  refine ⟨hCont.aestronglyMeasurable, ?_⟩
  have hIntegrand : localizeGradient P c N β u = localizeGradient P₀ c N β u := by
    funext b
    unfold localizeGradient
    rw [share_pull_adjoint_eq P P₀]
  rw [hIntegrand]
  exact hInt

end QG.Scalar.Fields
