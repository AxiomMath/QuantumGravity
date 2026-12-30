import QG.Scalar.Fields.Newton.Evolution.HighSolvedGrowth

/-! Order bounds for the solved arc at unit coupling. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- At each fixed order, vanishing physical energy inputs give a uniform
bound over all dates of the unit-coupling arc. -/
theorem orbit_unit_zero {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {T : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop) (hT : 0 ≤ T)
    (hClock : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) T (y n) (z n) (grad n))
    (hSmall : ∀ m, Tendsto (fun n => xNorm m (toEnergy c (x n))) atTop (𝓝 0)) :
    ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm m (y n s) ≤ C := by
  intro m
  let k := max 6 m
  obtain ⟨C, δ, hC, hδ, hGrowth⟩ := high_solved_growth S trial ha hWide hAngular (le_max_left 6 m)
  have hScaled : Tendsto (fun n => (1 + (T+1))*xNorm k (toEnergy c (x n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hSmall k).const_mul (1 + (T+1))
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [hL.eventually hGrowth, hClock, hLive, hArc, hScaled.eventually_le_const hδ,
    (hSmall k).eventually_le_const zero_lt_one] with n hGrowthN hClockN hLiveN hArcN hCutN hInputN
  obtain ⟨hl, h⟩ := hArcN
  have hSizes := (hGrowthN h hT hClockN hLiveN hCutN).2.2
  intro s hs
  have hSize := (hSizes s (hs.trans (le_add_of_nonneg_right zero_le_one))).1
  refine (lower_X (le_max_right 6 m) (h.smooth s k)).2.trans (hSize.trans ?_)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hInputN hC.le

end QG.Scalar.Dynamics.Einstein
