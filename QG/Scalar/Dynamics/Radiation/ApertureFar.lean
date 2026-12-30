import QG.Scalar.Fields.Newton.Activation.HighApertureWait

/-! The shared signed wait fixes its exit before either coefficient.
Restrict that solution and its closing observation to the positive clock. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation.Aperture

open ScalarModel Boson Recognition Scattering Fields QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Dynamics.Einstein Witness QG.Approximation Canonical QG.Spectral
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem far :
    ∀ {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : Trial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (_hU : U.fit = S.fit)
    (_hr : F.radial = RadialRegistration.factor S.core bnd)
    (_ha : S.blocks.a ≤ highFlightCap c) (_hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (_hAngular : Angular S.design trial.stages)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (_windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (_hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (_hW : TrialOnsets S.design.windows)
    (_hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (_hCap : S.blocks.a ≤ broadThinCap c)
    (_hSlow : ∀ᶠ j in atTop, bits j ≤ j)
    {L b : ℕ → ℝ} {δ : ℝ} (_hs : SmallSignal L b) (_hδ : 0 < δ)
    (_hClock : ∃ ε > (0:ℝ), ∀ᶠ n in atTop,
      ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))),
    BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p (RadialRegistration.operating S.core o))
      (D.factors F p (RadialRegistration.operating S.core o)) completedSectors L b (fun _ _ => True) := by
  intro c A S bits ℓ C₀ trial U r₀ cap horizon D axes m F p o bnd hU hr ha wide angular
    E cost rate old first windows hRate onsets hPay thin slow L b δ hs hδ _
  obtain ⟨_, atCut⟩ :=
    high_aperture_endpoints S trial ha wide angular windows hRate onsets hPay thin slow
  have ends {L b} (h : SmallSignal L b) := atCut D F p o bnd hU hr h hδ
  exact high_endpoints_far ends hs

end QG.Scalar.Dynamics.Radiation.Aperture
