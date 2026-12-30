import QG.Scalar.Fields.Newton.Evolution.HighSolvedGrowth
import QG.Scalar.Fields.Newton.Angular.HighLowTrial
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitGradient

/-! Bounds on the full gradient and the low-frequency part of the
unit-strength signed solution on the extended interval. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_add_le xNorm_nonneg)
open QG.Scalar.Dynamics.Einstein (MiddleInput orbit_unit_inverse orbit_unit_gradient)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- A preparation radius depending only on the bank and tolerance controls
order six of the solution and both gradient bounds along the signed interval. -/
theorem high_solved_unit_control {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {τ : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp},
      Tendsto L atTop atTop → MiddleInput (fun _ => 1) x → 0 ≤ τ →
      (∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) →
      (∀ᶠ n in atTop, ∃ hl : 0 < L n, HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n)) →
      (∀ᶠ n in atTop, (1+(τ+1))*xNorm 6 (toEnergy c (x n)) ≤ δ) →
      ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ τ+1 →
        xNorm 6 (y n s) ≤ η ∧ xNorm 3 (grad n (y n s)) ≤ K ∧
        ∀ u ∈ Ioc (0 : ℝ) 1,
          normAmp ((Metric.ball (0 : Space3) u).indicator (grad n (y n s))) ≤ K * Real.sqrt u := by
  obtain ⟨C, δ₀, hC, hδ₀, hGrowth⟩ := high_solved_growth S trial ha hWide hAngular (m := 6) le_rfl
  obtain ⟨ρ, D, hρ, hD, hTest⟩ := high_low_trial S trial ha hWide hAngular
  let t := min 1 (min ρ η)
  have ht₀ : 0 < t := lt_min zero_lt_one (lt_min hρ hη)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htρ : t ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have htη : t ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  let δ := min δ₀ (min 1 (t / C))
  refine ⟨δ, lt_min hδ₀ (lt_min zero_lt_one (div_pos ht₀ hC)), ?_⟩
  intro L x B τ y z grad hL hx hτ hClock hLive hArc hSmall
  have hT : 0 ≤ τ + 1 := by positivity
  have hSolve : ∀ᶠ n in atTop, solves 2 (grad n) (toEnergy c (x n)) (y n) (τ+1) := by
    filter_upwards [hArc] with n hn
    obtain ⟨_, h⟩ := hn
    exact h.solution
  have hSize : ∀ᶠ n in atTop, ∀ s, |s| ≤ τ+1 →
      xNorm 6 (y n s) ≤ t ∧ xNorm 6 (grad n (y n s)) ≤ C + 1 := by
    filter_upwards [hL.eventually hGrowth, hClock, hLive, hArc, hSmall]
      with n hGrowthₙ hClockₙ hLiveₙ hArcₙ hSmallₙ
    obtain ⟨_, h⟩ := hArcₙ
    let d := xNorm 6 (toEnergy c (x n))
    have hd₀ : 0 ≤ d := xNorm_nonneg _ _
    have hd : d ≤ δ :=
      (le_mul_of_one_le_left hd₀ (le_add_of_nonneg_right hT)).trans hSmallₙ
    have hd₁ : d ≤ 1 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdC : C*d ≤ t :=
      (le_div_iff₀' hC).mp (hd.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hSizes := (hGrowthₙ h hτ hClockₙ hLiveₙ (hSmallₙ.trans (min_le_left _ _))).2.2
    intro s hs
    have hY := h.smooth s 6
    have hG := (h.gradient s).1 6
    have hYSize := (hSizes s hs).1.trans hdC
    have hDiff := x_sub hG hY
    have hDiffSize : xNorm 6 (grad n (y n s) - y n s) ≤ C := by
      exact (hSizes s hs).2.1.trans
        (mul_le_of_le_one_right hC.le (pow_le_one₀ hd₀ hd₁ (n := 2)))
    refine ⟨hYSize, ?_⟩
    calc
      _ = xNorm 6 ((grad n (y n s) - y n s) + y n s) := by rw [sub_add_cancel]
      _ ≤ xNorm 6 (grad n (y n s) - y n s) + xNorm 6 (y n s) := xNorm_add_le hDiff hY
      _ ≤ C + 1 := add_le_add hDiffSize (hYSize.trans ht₁)
  have hGrad : ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ τ+1 →
      X 2 (grad n (y n s)) ∧ xNorm 2 (grad n (y n s)) ≤ M := by
    refine ⟨C + 1, by positivity, ?_⟩
    filter_upwards [hArc, hSize] with n hArcₙ hSizeₙ
    obtain ⟨_, h⟩ := hArcₙ
    intro s hs
    exact ⟨(h.gradient s).1 2,
      (lower_X (by decide : 2 ≤ 6) ((h.gradient s).1 6)).2.trans (hSizeₙ s hs).2⟩
  have hInverse := orbit_unit_inverse c hT hx hSolve hGrad
  have hNonlinear : ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ τ+1 →
      ∀ u ∈ Ioc (0 : ℝ) 1,
        normAmp ((Metric.ball (0 : Space3) u).indicator (grad n (y n s) - y n s)) ≤
          M * Real.sqrt u := by
    obtain ⟨I, hI, hInverse⟩ := hInverse
    refine ⟨D*t*I, by positivity [ht₀, zero_le_one.trans hI], ?_⟩
    filter_upwards [hL.eventually hTest, hArc, hClock, hLive, hSize, hInverse]
      with n hTestₙ hArcₙ hClockₙ hLiveₙ hSizeₙ hInverseₙ
    obtain ⟨hl, h⟩ := hArcₙ
    intro s hs
    have hY := h.smooth s
    obtain ⟨hG, hPoint⟩ := h.gradient s
    have hRep : newtonPoint (grad n (y n s) - y n s) =
        newtonGradient (highBank S trial hl (B n)) (newtonPoint (y n s)) := by
      rw [newton_point_sub (hG 2) (hY 2), hPoint, add_sub_cancel_left]
    have hYSize : xNorm 2 (y n s) ≤ t :=
      (lower_X (by decide : 2 ≤ 6) (hY 6)).2.trans (hSizeₙ s hs).1
    obtain ⟨hWeight, hWeightSize⟩ := hInverseₙ s hs
    exact hTestₙ hl h.incident.2 hClockₙ hLiveₙ h.price.1 (hY 2) (x_sub (hG 2) (hY 2))
      hRep hYSize htρ (ht₁.trans hI) hWeight hWeightSize
  obtain ⟨M, hM, hLow⟩ := orbit_unit_gradient hSolve hGrad hInverse hNonlinear
  refine ⟨max (C+1) M, hM.trans (le_max_right _ _), ?_⟩
  filter_upwards [hArc, hSize, hLow] with n hArcₙ hSizeₙ hLowₙ
  obtain ⟨_, h⟩ := hArcₙ
  intro s hs
  obtain ⟨hYSize, hGSize⟩ := hSizeₙ s hs
  refine ⟨hYSize.trans htη, ?_, fun u hu => ?_⟩
  · exact (lower_X (by decide : 3 ≤ 6) ((h.gradient s).1 6)).2.trans
      (hGSize.trans (le_max_left _ _))
  · exact ((hLowₙ s hs).2.2 u hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end QG.Scalar.Fields
