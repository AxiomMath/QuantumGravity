import QG.Scalar.Fields.Newton.Angular.HighLowTrial
import QG.Scalar.Fields.Newton.Evolution.HighSolvedSize
import QG.Scalar.Fields.Newton.Evolution.HighForcedWeight

/-! The singular first label of the difference from free motion
along the actual finite signed solution. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Dynamics.Einstein (MiddleInput)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {τ : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hb₀ : ∀ᶠ n in atTop, 0 < b n) (hx : MiddleInput b x) (hτ : 0 ≤ τ)
    (hClock : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n))

include ha hWide hAngular hL hb hb₀ hx hτ hClock hLive hArc

/-- The nonlinear forcing has a common quadratic price on the
extended interval in order two and on every infrared ball. -/
theorem high_solved_low :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ τ+1 →
      let g := grad n (y n s) - y n s
      xNorm 2 g ≤ C*(b n)^2 ∧
        ∀ u ∈ Ioc (0:ℝ) 1,
          normAmp ((Metric.ball (0 : Space3) u).indicator g) ≤ C*(b n)^2*Real.sqrt u := by
  obtain ⟨ρ,D,hρ,hD,hTest⟩ := high_low_trial S trial ha hWide hAngular
  obtain ⟨C,hC,hSize⟩ := high_solved_size S trial ha hWide hAngular
    hL hb hb₀ hx hτ hClock hLive hArc (m := 6) le_rfl
  have hSmall := (hb.const_mul C).eventually_le_const
    (by simpa only [mul_zero] using hρ : C*0 < ρ)
  let K := max C (D*C^2)
  refine ⟨K,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hL.eventually hTest,hArc,hClock,hLive,hSize,hSmall]
    with n hTestN hn hFloor hB hSizeN hSmallN
  obtain ⟨hl,h⟩ := hn
  intro s hs g
  obtain ⟨hy,hg,hw,hI⟩ := hSizeN s hs
  have hY := h.smooth s
  obtain ⟨hG,hPoint⟩ := h.gradient s
  have hRep : newtonPoint g =
      newtonGradient (highBank S trial hl (B n)) (newtonPoint (y n s)) := by
    dsimp only [g]
    rw [newton_point_sub (hG 2) (hY 2),hPoint,add_sub_cancel_left]
  have h₆ : X 6 g := x_sub (hG 6) (hY 6)
  have h₂ : xNorm 2 (y n s) ≤ C*b n := (lower_X (by decide : 2 ≤ 6) (hY 6)).2.trans hy
  refine ⟨((lower_X (by decide : 2 ≤ 6) h₆).2.trans hg).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  intro u hu
  have hPrice := hTestN hl h.incident.2 hFloor hB h.price.1 (hY 2)
    (x_sub (hG 2) (hY 2)) hRep h₂ hSmallN le_rfl hw hI u hu
  rw [mul_assoc D (C * b n) (C * b n), ← pow_two (C * b n), mul_pow, ← mul_assoc] at hPrice
  exact hPrice.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sq_nonneg _)) (Real.sqrt_nonneg _))

/-- The normalized infrared price is uniform over signed exit dates.
It includes the time factor for shorter waits. -/
theorem high_solved_weight :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ τ+1 →
      let w := weightAmp (labelWeight 1)
        (toAmp c (y n s - freeFlight s (toEnergy c (x n))))
      Amplitude w ∧ normAmp w ≤ C * |s| * (b n)^2 := by
  obtain ⟨M,hM,hWeight⟩ := high_forced_weight c
  obtain ⟨C,hC,hPrice⟩ := high_solved_low S trial ha hWide hAngular
    hL hb hb₀ hx hτ hClock hLive hArc
  refine ⟨M*C,mul_nonneg hM hC.le,?_⟩
  filter_upwards [hArc,hPrice] with n hn hP
  obtain ⟨_,h⟩ := hn
  intro s hs w
  have hInside := uIcc_subset_Icc (abs_le.mp (abs_zero.le.trans (abs_nonneg s |>.trans hs)))
    (abs_le.mp hs)
  have hStep := hWeight h.solution hs (U := C*(b n)^2) (fun r hr =>
    ⟨(h.gradient r).1,hP r (abs_le.mpr (hInside hr))⟩)
  exact ⟨hStep.1,hStep.2.trans_eq (by ring)⟩

end QG.Scalar.Fields
