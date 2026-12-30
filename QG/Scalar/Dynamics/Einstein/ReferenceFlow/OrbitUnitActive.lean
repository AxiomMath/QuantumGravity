import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitDelay

/-! `sp:II:dy:fit-theorem`. The signed high clock at unit strength on the registered cut,
with the same laboratory image as response. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Radiation
open Witness QG.Approximation Scattering Canonical Fields
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- Select the small slab caps before the histories and use the actual
particle flight on a strict subsequence of the moving signed dates.
The shared laboratory image is fixed before the marked word. -/
theorem orbit_unit_active (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
      S.blocks.a ≤ a₀ → ∀ (ha : S.blocks.a ≤ highFlightCap c)
      (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
      (hAngular : HighTrialAngular S.design trial.stages),
    ∃ δ > (0:ℝ), ∃ τ > (0:ℝ),
    ∀ {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), cap ≤ δ → horizon ≤ τ →
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
      (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      F.radial = RadialRegistration.factor S.core bnd →
    ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows first →
      (∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|) →
      TrialOnsets S.design.windows → (∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|) →
      S.blocks.a ≤ broadThinCap c → (∀ᶠ j in atTop, bits j ≤ j) →
    ∀ (P : (ℕ → ℝ) → (ℕ → Amp) → Prop),
      (∀ {L x} {φ : ℕ → ℕ}, P L x → StrictMono φ → P (L ∘ φ) (x ∘ φ)) →
      (∀ {L x w}, P L x →
        BroadLabImage (high_solved_menu S trial ha hWide hAngular).choose L x w → P L w) →
    let ops := RadialRegistration.operating S.core o
    OrbitActiveClock (D.background F p ops) (D.factors F p ops) (lateShear c)
      completedSectors S.design.windows P := by
  obtain ⟨a,ha,prepare⟩ := orbit_unit_before_delays c
  refine ⟨a,ha,?_⟩
  intro A S bits ℓ C₀ trial hScale hFlight hWide angular
  obtain ⟨δ,hδ,τ,hτ,use⟩ := prepare S trial hScale hFlight hWide angular
  exact ⟨δ,hδ,τ,hτ,use S trial ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩⟩

end QG.Scalar.Dynamics.Einstein
