import QG.Scalar.Fields.Newton.Evolution.HighSolvedEquation

/-! Physical readings and tracking jets on finite menus of late rows. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Dynamics.Einstein (OrbitRowReading OrbitTrackingJets)
open Canonical.CellRegion (scale)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- Every row at a retained index has the physical Gram reading. -/
theorem high_menu_reading :
    ∀ {L : ℝ} (hL : 0 < L) {i : ℕ} (hi : S.blocks.trialPower ≤ i),
      OrbitRowReading S.design trial.stages hL hi (highTrialRow S.design trial.stages hL i) := by
  intro L hL i hi f hf
  have hj := (trial.stages.onset i hi).choose
  rw [high_trial_row_eq S.design trial.stages hL hi hj]
  exact high_phase_gram S.design trial.stages hL hj hf

/-- Any menu of at most two late rows at the specified scale has the
same order-six tracking bounds, uniformly over the choice of menu. -/
theorem high_menu_jets (ha : S.blocks.a ≤ highFlightCap c)
    (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages) :
    ∃ r₀ D : ℝ, 0 < r₀ ∧ 0 < D ∧ ∃ I : ℕ,
      ∀ {r : ℝ}, r ≤ r₀ → ∀ {N : ℝ} (hN : 0 < N) (B : Finset ℕ), B.card ≤ 2 →
        (∀ i ∈ B, I ≤ i ∧ 1 ≤ N / scale i) → OrbitTrackingJets r D (highBank S trial hN B) := by
  obtain ⟨r₀,D,hr₀,hD,hRows⟩ := high_trial_estimate S.design trial.stages trial.controls
    trial.positive (high_flight_size ha) trial.width
    (((high_cone_dilation c _).and hWide).mono fun _ h => h.1.trans h.2) hAngular (m := 6) le_rfl
  obtain ⟨I,hI⟩ := eventually_atTop.mp hRows
  refine ⟨r₀,2*D,hr₀,by positivity,I,?_⟩
  intro r hr N hN B hCard hList
  have hRow (i : ℕ) (hi : i ∈ B) := hI i (hList i hi).1 hN (hList i hi).2
  have hPrice := high_price_sum B (fun i hi => (hRow i hi).1)
  refine ⟨hPrice.1,hPrice.2.1,?_⟩
  intro y hy hSmall
  obtain ⟨R,hR,hEq,hTwo⟩ := high_row_scale (by decide : 2 ≤ 6) hy
  have hSum := high_row_sum B (V := highTrialRow S.design trial.stages hN)
    (fun i hi => (hRow i hi).1) (fun i hi => (hRow i hi).2.2 hy (hSmall.trans hr) hR hEq hTwo)
  have hCard' : (B.card : ℝ) ≤ 2 := by exact_mod_cast hCard
  have hEst := hSum.mono (mul_le_mul_of_nonneg_right hCard' hD.le)
  obtain ⟨g,hg,hRep,_,hBound,_⟩ := hEst.1
  exact ⟨⟨g,hg,hRep,hBound⟩,hEst.2.1,R,hR,hEq,hEst.2.2⟩

end QG.Scalar.Fields
