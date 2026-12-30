import QG.Scalar.Fields.Newton.Angular.HighConeChart
import QG.Scalar.Fields.Newton.Angular.HighConeTaylor
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

/-! The stage bias absorbs the localization error in the cone defect. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open Canonical.CellRegion (bandScale)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private remainder_bounds from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
open private remainderCut from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

private theorem high_cone_weight {R : ℝ} {z : Amp} (hz : X 2 z)
    (hSupport : ∀ᵐ k ∂volume, R < ‖k‖ → z k = 0) :
    xNorm 2 z ≤ (1 + R ^ 2) * normAmp z := by
  let U : Set Space3 := {k | ‖k‖ ≤ R}
  let w : Space3 → ℝ := U.indicator fun k => bracket k ^ 2
  have hMeas : Measurable w := by
    apply Measurable.indicator _ (measurableSet_le measurable_norm measurable_const)
    unfold bracket
    fun_prop
  have hw (k : Space3) : |w k| ≤ (1 + R ^ 2) * bracket k ^ (0 : ℕ) := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ U
    · have hle : ‖k‖ ≤ R := hk
      rw [show w k = bracket k ^ 2 from indicator_of_mem hk _, abs_of_nonneg (sq_nonneg _),
        bracket, Real.sq_sqrt (by positivity)]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg k) hle 2)
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity
  have he : xWeight 2 z =ᵐ[volume] weightedAmp z w := by
    filter_upwards [hSupport] with k hk
    by_cases h : k ∈ U
    · simp only [xWeight, weightedAmp, w, indicator_of_mem h]
    · have hz₀ := hk (lt_of_not_ge h)
      simp [xWeight, weightedAmp, hz₀]
  have hNorm : normAmp (xWeight 2 z) = normAmp (weightedAmp z w) := by
    unfold normAmp
    rw [realFrame_pair_congr he he]
  unfold xNorm
  rw [hNorm]
  have h := (weighted_amplitude_of_X (lower_X (Nat.zero_le 2) hz).1 hMeas hw).2
  have hZero : xWeight 0 z = z := by
    funext k
    simp [xWeight, weightedAmp]
  simpa only [xNorm, hZero] using h

/-- A uniform strong radius suffices for the biased cone estimate. The
additive defect tolerance is chosen separately at each stage. -/
theorem high_cone_bias (c : Constants)
    (hCone : ∃ ρ > 0, ∀ {R : ℝ} {z : Amp}, 0 ≤ R → inBall ρ z →
      (∀ᵐ k ∂volume, R < ‖k‖ → z k = 0) → ‖flux z‖ ≤ (einsteinStationary c).E z) :
    ∃ r > 0, ∀ a > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∃ ε > 0, ∀ {z : Amp}, ∀ hz : X 2 z,
      (∀ᵐ k ∂volume, 2 * (bandScale j) ^ 16 / c.length < ‖k‖ → z k = 0) →
      xNorm 2 z ≤ r → ∀ d ≥ (0 : ℝ), trialOrderedPhysicalDefect z ≤ d + ε →
      -d ≤ trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (j ^ 4) (trialStrongPoint hz) +
        trialOrderedStageBeta a j * normAmp z ^ 2 := by
  obtain ⟨r₁, hr₁, hPhysical⟩ := high_cone_chart_of_stationary c hCone
  obtain ⟨r₂, hr₂, hTaylor⟩ := high_cone_taylor_stage c
  obtain ⟨r₃, B, hr₃, hB, hCubic⟩ := remainder_bounds c
  let r := min r₁ (min r₂ r₃)
  refine ⟨r, lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro a ha
  filter_upwards [eventually_ge_atTop (2 : ℕ), hTaylor a ha] with j hj hStage
  let R := 2 * (bandScale j) ^ 16 / c.length
  let D := 1 + 4 * (bandScale j) ^ 32 / c.length ^ 2
  let β := trialOrderedStageBeta a j
  let b := (β / 2) / (B * D ^ 3)
  let ε := (β / 2) * b ^ 2
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hBand : 0 ≤ bandScale j := (Real.exp_pos _).le
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hβ : 0 < β := by dsimp only [β, trialOrderedStageBeta]; positivity
  have hDiv : 0 < B * D ^ 3 := mul_pos hB (pow_pos hD 3)
  have hb : 0 < b := div_pos (half_pos hβ) hDiv
  refine ⟨ε, mul_pos (half_pos hβ) (pow_pos hb 2), ?_⟩
  intro z hz hSupport hSize d hd hDefect
  let u := normAmp z
  let Z := trialStrongPoint hz
  let F := trialEinsteinPhysicalRemainder c
  let T := trialTaylorCutoff F (j ^ 4) Z
  change -d ≤ T + β * u ^ 2
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hNorm : ‖Z‖ ≤ xNorm 2 z := coordinates_norm_le_xNorm hz
  have hDR : 1 + R ^ 2 = D := by
    dsimp only [R, D]
    rw [div_pow, mul_pow, ← pow_mul]
    norm_num
  have hBound : ‖Z‖ ≤ D * u := hNorm.trans (by
    rw [← hDR]
    exact high_cone_weight hz hSupport)
  have hBias : 0 ≤ β * u ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
  by_cases hSmall : u ≤ b
  · have hDegree : j ^ 4 - 2 + 2 = j ^ 4 :=
      Nat.sub_add_cancel (hj.trans (le_self_pow₀ (show 1 ≤ j by omega) (by decide)))
    have hAbs := (hCubic (j ^ 4 - 2) Z
      (hNorm.trans (hSize.trans ((min_le_right _ _).trans (min_le_right _ _))))).1
    rw [remainderCut, hDegree] at hAbs
    have hSmallPrice : B * ‖Z‖ ^ 3 ≤ (β / 2) * u ^ 2 := calc
      _ ≤ B * (D * u) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBound 3) hB.le
      _ = (u * (B * D ^ 3)) * u ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hDiv).mp hSmall) (sq_nonneg _)
    have hLower : -(B * ‖Z‖ ^ 3) ≤ T := (abs_le.mp hAbs).1
    linarith only [hLower, hSmallPrice, hBias, hd]
  · have hPay : ε ≤ (β / 2) * u ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb.le (le_of_not_ge hSmall) 2) (half_pos hβ).le
    have hTail : |T - F Z| ≤ β / 8 * u ^ 2 :=
      hStage Z hu (hNorm.trans (hSize.trans ((min_le_right _ _).trans (min_le_left _ _)))) hBound
    have hPhysicalCone : ‖flux z‖ ≤ u ^ 2 + F Z :=
      hPhysical hR hz hSupport (hSize.trans (min_le_left _ _))
    change u ^ 2 - ‖flux z‖ ≤ d + ε at hDefect
    have hTailLower := (abs_le.mp hTail).1
    linarith only [hPay, hPhysicalCone, hDefect, hTailLower, hBias]

end QG.Scalar.Fields
