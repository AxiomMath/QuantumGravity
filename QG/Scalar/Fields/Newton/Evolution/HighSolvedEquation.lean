import QG.Scalar.Fields.Newton.Evolution.HighSolvedGrowth
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingPath

/-! Order-six comparison for the positive restart. The chart can
be decreased after the row bounds have been chosen. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Dynamics.Einstein (OrbitSignedEquation OrbitTrackingJets OrbitRowReading OrbitRowRegular)
open Canonical.CellRegion (scale)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- The positive-entrance comparison reads both edges of the
selected row even on test labels with singular inverse energy. -/
theorem high_selected_tracking_rows :
    ∃ r₀ D : ℝ, 0 < r₀ ∧ 0 < D ∧ ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L),
    ∀ hi : S.blocks.trialPower ≤ i, 1 ≤ L / scale i →
      ∀ {r : ℝ}, r ≤ 1 → r ≤ r₀ →
      OrbitRowReading S.design trial.stages hL hi (highTrialRow S.design trial.stages hL i) ∧
      OrbitRowRegular r D (highTrialRow S.design trial.stages hL i) := by
  obtain ⟨r₀,D,hr₀,hD,hRows⟩ := high_trial_estimate S.design trial.stages trial.controls
    trial.positive (high_flight_size ha) trial.width
    (((high_cone_dilation c _).and hWide).mono fun _ h => h.1.trans h.2) hAngular (m := 6) le_rfl
  refine ⟨r₀,D,hr₀,hD,?_⟩
  filter_upwards [hRows] with i hi
  intro L hL hTrial hs r hUnit hr
  obtain ⟨hPrice,_,hEst⟩ := hi hL hs
  constructor
  · intro f hf
    have hj := (trial.stages.onset i hTrial).choose
    rw [high_trial_row_eq S.design trial.stages hL hTrial hj]
    exact high_phase_gram S.design trial.stages hL hj hf
  · apply OrbitTrackingJets.regular _ hD.le hUnit
    refine ⟨hPrice.1,hPrice.2.1,?_⟩
    intro u hu hSmall
    obtain ⟨R,hR,hEq,hTwo⟩ := high_row_scale (by decide : 2 ≤ 6) hu
    have hRows := hEst hu (hSmall.trans hr) hR hEq hTwo
    obtain ⟨g,hg,hRep,_,hBound,_⟩ := hRows.1
    exact ⟨⟨g,hg,hRep,hBound⟩,hRows.2.1,R,hR,hEq,hRows.2.2⟩

/-- The signed physical solution satisfies the tracking equation
on any smaller chart, under one order-six incident test chosen
before the trajectory. The bounds include the continuation unit. -/
theorem high_solved_equation :
    ∃ r₀ D : ℝ, 0 < r₀ ∧ 0 < D ∧ ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
    ∃ γ > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {hL : 0 < L} {B : Finset ℕ} {x : Amp} {T : ℝ} {y z : ℝ → Amp} {grad : Amp → Amp},
      HighSolvedArc S trial hL B x T y z grad → 0 ≤ T →
      L^(99/100:ℝ) ≤ L*xNorm 0 (toEnergy c x)^2 →
      HighLive (c.mass*S.blocks.a) (L*xNorm 0 (toEnergy c x)^2) B →
      (1+(T+1))*xNorm 6 (toEnergy c x) ≤ γ →
      OrbitSignedEquation r D T (highBank S trial hL B) (toEnergy c x) y grad := by
  obtain ⟨r₀,D,hr₀,hD,hJets⟩ := high_selected_sum_estimate S trial ha hWide hAngular (m := 6) le_rfl
  obtain ⟨C,δ,hC,hδ,hSize⟩ := high_solved_growth S trial ha hWide hAngular (m := 6) le_rfl
  refine ⟨r₀,D,hr₀,hD,?_⟩
  intro r hr hr'
  refine ⟨min δ (r/2/C),lt_min hδ (by positivity),?_⟩
  filter_upwards [hJets,hSize] with L hJ hS
  intro hL B x T y z grad h hT hClock hLive hSmall
  have grow := (hS h hT hClock hLive (le_min_iff.mp hSmall).1).2.2
  have h₀ : xNorm 6 (toEnergy c x) ≤ r/2/C :=
    (le_mul_of_one_le_left (xNorm_nonneg _ _) (by linarith only [hT] : 1 ≤ 1+(T+1))).trans
      (le_min_iff.mp hSmall).2
  refine ⟨⟨h.price.1,h.price.2.1,?_⟩,⟨h.solution.1,?_⟩,?_,fun s _ => h.gradient s⟩
  · intro u hu hSmallU
    obtain ⟨R,hR,hEq,hRows⟩ := hJ hL h.incident.2 hClock hLive u hu (hSmallU.trans hr')
    obtain ⟨g,hg,hRep,_,hBound,_⟩ := hRows.1
    exact ⟨⟨g,hg,hRep,hBound⟩,hRows.2.1,R,hR,hEq,hRows.2.2⟩
  · intro s hs
    exact h.solution.2 s (abs_le.mp ((abs_le.mpr hs).trans (lt_add_one _).le))
  · intro s hs
    exact (grow s (hs.trans (lt_add_one _).le)).1.trans ((le_div_iff₀' hC).mp h₀)

end QG.Scalar.Fields
