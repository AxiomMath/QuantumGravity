import QG.Scalar.Fields.Newton.Evolution.HighSolvedEquation
import QG.Scalar.Fields.Newton.Readings.HighPhaseHamiltonian

/-! `sp:II:dy:fit-theorem`. One positive radius for all the live rows and the signed
solution. The bound on the bank Hessian at this radius precedes every choice of initial
data and duration. -/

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

open Canonical.CellRegion (scale)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- The selection uses one smallness test at order six. The mixed
higher orders will only be priced after tracking. -/
theorem orbit_unit_equation :
    ∃ r C K γ : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ newtonPhaseRadius c S.blocks.a ∧
      0 < C ∧ 0 < K ∧ K*r ≤ 1/2 ∧ 0 < γ ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {hL : 0 < L} {B : Finset ℕ} {x : Amp} {T : ℝ} {y z : ℝ → Amp} {grad : Amp → Amp},
      HighSolvedArc S trial hL B x T y z grad → 0 ≤ T →
      L^(99/100:ℝ) ≤ L*xNorm 0 (toEnergy c x)^2 →
      HighLive (c.mass*S.blocks.a) (L*xNorm 0 (toEnergy c x)^2) B →
      (1+(T+1))*xNorm 6 (toEnergy c x) ≤ γ →
    let f := highTrialRow S.design trial.stages hL
    OrbitSignedEquation r K T (highBank S trial hL B) (toEnergy c x) y grad ∧
    ∀ i ∈ B, ContDiff ℝ ∞ (f i) ∧
      ∀ hi : S.blocks.trialPower ≤ i, 1 ≤ L / scale i →
        OrbitRowReading S.design trial.stages hL hi (f i) ∧ OrbitRowRegular r C (f i) := by
  obtain ⟨r₀,C,hr₀,hC,hRow⟩ := high_selected_tracking_rows S trial ha hWide hAngular
  obtain ⟨r₁,K,hr₁,hK,hArc⟩ := high_solved_equation S trial ha hWide hAngular
  have hRad := newton_phase_radius_pos c S.blocks.a_pos
  let r := min (min 1 (newtonPhaseRadius c S.blocks.a)) (min (min r₀ r₁) ((1/2)/K))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrSmall := le_min_iff.mp (le_refl r)
  have ⟨hOne,hRadius⟩ := le_min_iff.mp hrSmall.1
  have ⟨hRows,hSize⟩ := le_min_iff.mp hrSmall.2
  obtain ⟨γ,hγ,eqn⟩ := hArc hr (le_min_iff.mp hRows).2
  refine ⟨r,C,K,γ,hr,hOne,hRadius,hC,hK,(le_div_iff₀' hK).mp hSize,hγ,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hRow
  have hm := mul_pos (planck_pos c) S.blocks.a_pos
  filter_upwards [eqn,high_live_scales hm (max N S.blocks.trialPower)] with L hEq hScale
  intro hL B x T y z grad h hT hClock hLive hSmall f
  refine ⟨hEq h hT hClock hLive hSmall,?_⟩
  intro i hi
  obtain ⟨hLate,hDil⟩ := hScale h.incident.2 hClock hLive i hi
  have ⟨hIndex,hPower⟩ := max_le_iff.mp hLate
  have price := hN i hIndex hL hPower hDil hOne (le_min_iff.mp hRows).1
  refine ⟨?_,fun _ _ => price⟩
  have reg : OrbitRowRegular r C (f i) := price.2
  refine contDiff_infty_iff_fderiv.mpr ⟨fun z => (reg.pair z).differentiableAt,?_⟩
  rw [show fderiv ℝ (f i) = trialWeakPhasePair ∘ newtonGradient (f i) from
    funext fun z => (reg.pair z).fderiv]
  let E := ↥freeSpace
  let pair : E →L[ℝ] (E →L[ℝ] ℝ) := trialWeakPhasePair
  have hPair : ContDiff ℝ ∞ (fun x : E => pair x) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ) (n := ∞) pair
  exact hPair.comp reg.smooth

end QG.Scalar.Dynamics.Einstein
