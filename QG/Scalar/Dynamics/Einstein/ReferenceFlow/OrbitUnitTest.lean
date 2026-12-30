import QG.Scalar.Fields.Newton.Evolution.HighSolvedScreen
import QG.Scalar.Fields.Newton.Readings.HighPhaseSmooth
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitScreen
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenTest

/-! The solved screen gives both the norm bound and the error test
for the same moving variation. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Radiation QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (AmpCore TangentBound xNorm_nonneg)
open QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- The signed solution controls the tangent at every moving date of
its prescribed interval, including dates of either sign tending to zero. -/
theorem orbit_unit_test :
    ∃ γ > (0:ℝ), ∀ {L s : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
      {T : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp} {W : ℕ → Tangent},
      Tendsto L atTop atTop → ∀ hl : ∀ n, 0 < L n,
      (∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) →
      (∀ᶠ n in atTop, ∃ hl : 0 < L n,
        HighSolvedArc S trial hl (B n) (x n) T (y n) (z n) (grad n)) →
      (∀ᶠ n in atTop, (1+(T+1))*xNorm 6 (toEnergy c (x n)) ≤ γ) →
      (∀ᶠ n in atTop, |s n| ≤ T) → OrbitUnitScreen S trial L B z s W →
    let P n q := highPhaseSymmetrizer (highBank S trial (hl n) (B n)) (newtonPoint (y n q))
    ∀ᶠ n in atTop, TangentBound 2 (W n) ∧ OrbitScreenTest c (s n) (P n) (W n) := by
  obtain ⟨_,γ,_,hγ,hControl⟩ := high_solved_screen S trial ha hWide hAngular
  refine ⟨γ,hγ,?_⟩
  intro L s x B T y z grad W hL hl hClock hLive hArc hSize hs hScreen P
  obtain ⟨Q,V,hSecond,hImpl⟩ := hScreen
  filter_upwards [hL.eventually hControl,hClock,hLive,hArc,hSize,hs,hSecond,hImpl]
    with n control clock live arc size date second impl
  obtain ⟨_,h⟩ := arc
  obtain ⟨H,he⟩ := impl
  rw [he]
  have both := control h clock live size date second H
  exact ⟨H.bound both.1.1,both.2⟩

end QG.Scalar.Dynamics.Einstein
