import QG.Scalar.Fields.Newton.Evolution.HighLiveJet
import QG.Scalar.Fields.Newton.Evolution.HighSolvedScreen
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitOrders
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitScreen

/-! On the zero-energy branch the incident sequence still lies on
the high clock. Use its own live bank to obtain free tangent motion. -/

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

theorem orbit_unit_vanish {γ : ℝ} (hγ : 0 < γ) (H : Shear c) {u : Amp}
    (hu : xNorm 6 u = 0) (v : Amp) (t : ℝ) {L : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hClock : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hZero : ∀ m, Tendsto (fun n => xNorm m (toEnergy c (x n))) atTop (𝓝 0)) :
    ∃ T > |t|, (∀ᶠ n in atTop, (1+(T+1))*xNorm 6 (toEnergy c (x n)) ≤ γ) ∧
    ∃ B : ℕ → Finset ℕ,
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) ∧
    ∀ {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp},
      (∀ᶠ n in atTop, ∃ hl : 0 < L n,
        HighSolvedArc S trial hl (B n) (x n) T (y n) (z n) (grad n)) →
      OrbitUnitMotion S trial H hl B T y z u v t := by
  let T := |t|+1
  have ht : |t| < T := lt_add_one _
  have hT := (abs_nonneg t).trans ht.le
  have hSize := ((hZero 6).const_mul (1+(T+1))).eventually_le_const
    (by rw [mul_zero]; exact hγ : (1+(T+1))*0 < γ)
  obtain ⟨B,hB⟩ := high_live_bank S trial L x
  have hLive := hClock.mono fun n hn => hB n ((Real.rpow_pos_of_pos (hl n) _).trans_le hn)
  refine ⟨T,ht,hSize,B,hLive,?_⟩
  intro y z grad hArc
  refine ⟨orbit_unit_zero S trial ha hWide hAngular hL hT hClock hLive hArc hZero,?_⟩
  intro s p W hs _ _ hScreen
  obtain ⟨Q,V,hSecond,hImpl⟩ := hScreen
  obtain ⟨hBound,hFree,_⟩ := high_solved_convergence S trial ha hWide hAngular hL
    (hZero 6) hClock hLive hArc (hs.abs.eventually_le_const ht) hSecond hImpl
  exact ⟨hBound,fun _ => hFree,fun h => (h.ne hu.symm).elim⟩

end QG.Scalar.Dynamics.Einstein
