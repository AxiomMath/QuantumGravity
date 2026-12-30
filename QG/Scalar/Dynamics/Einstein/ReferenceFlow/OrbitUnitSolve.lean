import QG.Scalar.Fields.Newton.Evolution.HighSolvedUnit
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! Unit-strength signed solutions with the bounds required for the physical cut. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Scattering Fields Radiation
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- One order-six preparation threshold supplies the signed arc, the incident
energy cap, and the order-two and low-frequency bounds for the unit cut. -/
theorem orbit_unit_solve {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages) :
    ∃ δ > (0 : ℝ), ∀ {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {T : ℝ},
      Tendsto L atTop atTop → (∀ n, 0 < L n) → BroadEntry c L (fun _ => 1) x → 0 ≤ T →
      (∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) →
      (∀ᶠ n in atTop, (1+(T+1))*xNorm 6 (toEnergy c (x n)) ≤ δ) →
      ∃ (y z : ℕ → ℝ → Amp) (grad : ℕ → Amp → Amp),
        (∀ᶠ n in atTop, ∃ hl : 0 < L n,
          HighSolvedArc S trial hl (B n) (x n) T (y n) (z n) (grad n)) ∧
        (∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2) ∧
        (∀ᶠ n in atTop, ∀ q, |q| ≤ T →
          xNorm 2 (y n q) ≤ min 1 (Real.sqrt (c.mass*S.blocks.a)/4)) ∧
        ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ q, |q| ≤ T →
          X 2 (grad n (y n q)) ∧ xNorm 2 (grad n (y n q)) ≤ M ∧
          ∀ u ∈ Ioc (0 : ℝ) 1, normAmp ((Metric.ball (0 : Space3) u).indicator (grad n (y n q))) ≤
            M * Real.sqrt u := by
  obtain ⟨δSolve, hδSolve, hSolve⟩ := high_selected_solution S trial ha hWide hAngular
  obtain ⟨δControl, hδControl, hControl⟩ :=
    high_solved_unit_control S trial ha hWide hAngular (η := 1) zero_lt_one
  refine ⟨min δSolve δControl, lt_min hδSolve hδControl, ?_⟩
  intro L x B T hL hPos hx hT hClock hLive hPrep
  have hRows : ∀ᶠ n in atTop, ∃ y z grad, HighSolvedArc S trial (hPos n) (B n) (x n) T y z grad := by
    filter_upwards [hL.eventually hSolve, hClock, hLive, hPrep] with n solve clock live prep
    exact solve (hPos n) hT (hx.input.valid n) (hx.input.weighted n)
      (prep.trans (min_le_left _ _)) clock live
  obtain ⟨y, hY⟩ := hRows.choice
  obtain ⟨z, hZ⟩ := hY.choice
  obtain ⟨grad, hChosen⟩ := hZ.choice
  have hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n, HighSolvedArc S trial hl (B n) (x n) T (y n) (z n) (grad n) :=
    hChosen.mono fun n hn => ⟨hPos n, hn⟩
  have hInput : MiddleInput (fun _ => 1) x := by
    simpa only [abs_one] using hx.input
  obtain ⟨K, hK, hBound⟩ :=
    hControl hL hInput hT hClock hLive hArc (hPrep.mono fun _ hn => hn.trans (min_le_right _ _))
  have hExtended : T ≤ T+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨y, z, grad, hArc, ?_, ?_, K, hK, ?_⟩
  · filter_upwards [hChosen, hBound] with n hn bound
    rw [← hn.initial]
    have hZero : |(0 : ℝ)| ≤ T+1 := abs_zero.le.trans (hT.trans hExtended)
    have hNorm := (lower_X (by decide : 0 ≤ 6) (hn.smooth 0 6)).2.trans (bound 0 hZero).1
    exact (pow_le_pow_left₀ (xNorm_nonneg 0 _) hNorm 2).trans (by norm_num)
  · filter_upwards [hChosen, hBound] with n hn bound q hq
    refine le_min ((lower_X (by decide : 2 ≤ 6) (hn.smooth q 6)).2.trans (bound q (hq.trans hExtended)).1) ?_
    rw [← hn.agree q hq]
    exact (hn.small q).le
  · filter_upwards [hChosen, hBound] with n hn bound q hq
    obtain ⟨_, hGrad, hLow⟩ := bound q (hq.trans hExtended)
    have hOrders := (hn.gradient q).1
    exact ⟨hOrders 2, (lower_X (by decide : 2 ≤ 3) (hOrders 3)).2.trans hGrad, hLow⟩

end QG.Scalar.Dynamics.Einstein
