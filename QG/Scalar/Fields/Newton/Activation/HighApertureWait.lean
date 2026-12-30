import QG.Scalar.Fields.Newton.Activation.HighActivePrices
import QG.Scalar.Dynamics.Einstein.ScheduledStages
import QG.Scalar.Dynamics.Radiation.ApertureArcs
import QG.Scalar.Dynamics.Radiation.TrialSpecialization

/-! `sp:II:qu:cone` and `sp:II:dy:gradient-share`. Use the width chosen after the
saturation polynomials, before both roundings. The two time scales share the laboratory
extension of this trial. -/

noncomputable section

open Filter Set
open scoped QG.Scalar.Dynamics.Radiation.Aperture

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Witness Recognition Scattering QG.Scalar.Laboratory
open QG.Approximation QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The same laboratory extension for both time scales at the installed width. -/
theorem high_aperture_menu :
    ∀ {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
    (trial : Aperture.Trial S.fit completedSectors bits ℓ C₀),
    S.blocks.a ≤ highFlightCap c → (∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j) →
    Aperture.Angular S.design trial.stages →
    ∃ G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
    (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
    ∃ δ > (0:ℝ), ∀ {L s : ℕ → ℝ} {x p : ℕ → Amp} {B : ℕ → Finset ℕ} {τ : ℝ}
      {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp},
      Tendsto L atTop atTop → MiddleInput (fun _ => 1) x → 0 ≤ τ →
      (∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
        (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) →
      (∀ᶠ n in atTop, ∃ hl : 0 < L n,
        Aperture.SolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n)) →
      (∀ᶠ n in atTop, (1+(τ+1))*xNorm 6 (toEnergy c (x n)) ≤ δ) →
      (∀ᶠ n in atTop, |s n| ≤ τ ∧ p n = toAmp c (z n (s n))) →
      BroadLabImage G L x p :=
  @(trial_proof% high_solved_menu [
    EinsteinStages ↦ Aperture.Stages, ChosenTrial ↦ Aperture.Trial,
    HighTrialAngular ↦ Aperture.Angular, high_trial_schedule ↦ QG.Scalar.Dynamics.Einstein.Scheduled.schedule,
    high_selected_strong ↦ Aperture.strong,
    newtonDyadValue ↦ Aperture.dyadValue, newtonSignedValue ↦ Aperture.signedValue,
    highTrialRow ↦ Aperture.trialRow, highBank ↦ Aperture.bank,
    HighSolvedArc ↦ Aperture.SolvedArc, BroadTrialArc ↦ Aperture.Arc])

/-- At any registered cut on these rows the signed waits, common
phase and closing observation hold for every shrinking signal. -/
theorem high_aperture_endpoints :
    ∀ {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
      {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : Aperture.Trial S.fit completedSectors bits ℓ C₀)
      (ha : S.blocks.a ≤ highFlightCap c) (wide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
      (angular : Aperture.Angular S.design trial.stages)
      {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ},
    WindowTests E (newtonWindowCost cost rate) S.design.windows first →
    (∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|) →
    TrialOnsets S.design.windows → (∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|) →
    S.blocks.a ≤ broadThinCap c → (∀ᶠ j in atTop, bits j ≤ j) →
    let G := (high_aperture_menu S trial ha wide angular).choose
    (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
    ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
      {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
      (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      F.radial = RadialRegistration.factor S.core bnd →
    ∀ {L b : ℕ → ℝ} {δ : ℝ}, SmallSignal L b → 0 < δ →
      HighSignedEndpoints S.design.windows δ S.blocks.a G D F p
        (RadialRegistration.operating S.core o) L b :=
  @(trial_proof% high_selected_endpoints [
    EinsteinStages ↦ Aperture.Stages, ChosenTrial ↦ Aperture.Trial,
    HighTrialAngular ↦ Aperture.Angular, high_trial_schedule ↦ QG.Scalar.Dynamics.Einstein.Scheduled.schedule,
    high_selected_strong ↦ Aperture.strong,
    newtonDyadValue ↦ Aperture.dyadValue, newtonSignedValue ↦ Aperture.signedValue,
    highTrialRow ↦ Aperture.trialRow, highBank ↦ Aperture.bank,
    HighSolvedArc ↦ Aperture.SolvedArc, BroadTrialArc ↦ Aperture.Arc,
    high_solved_menu ↦ high_aperture_menu])

/-- On the aperture selected by Einstein.aperture_chosen_trial, choose
one laboratory and floor before the word. The response and radiation
steps at each subsequent cut use those same prices. -/
theorem high_aperture_prices :
    ∀ {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N),
    ∀ᶠ j₀ in atTop, ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
      (trial : Aperture.Trial S.fit completedSectors bits ℓ C₀)
      (ha : S.blocks.a ≤ highFlightCap c) (wide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
      (angular : Aperture.Angular S.design trial.stages),
      S.blocks.a ≤ broadThinCap c → (∀ᶠ j in atTop, bits j ≤ j) →
      ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost old : ℕ → ℝ} {price : ℕ → ℕ → ℝ} {power : ℕ},
      WindowTests E (newtonWindowCost cost
        (highStageRate (highSignedRate c C₀ ℓ S.blocks.a bits old)
          (broadThinJointCost ℓ price))) S.design.windows power →
      ∀ {η δ : ℝ} {Z : Choice c C 25 η j₀ S.design.windows}
        {visible : ℕ} (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → TrialOnsets S.design.windows →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
      (∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l) →
      let G := (high_aperture_menu S trial ha wide angular).choose
      ∃ (lab : ℕ → Set RealFrameAmbient) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop),
        OrbitMenu C Z.window δ S.blocks.a lab P ∧
        (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
        (∀ {L x y}, P L x → BroadLabImage G L x y → P L y) ∧
        ∀ s : Schedule, ∃ floor : ℕ → ℝ, ∀ {space species : ℕ → ℝ} {first : ℕ}
          {shell : ℕ → Op completedHilbert} (Q : PhysicalWord S Y motion s first space species shell),
          floor ≤ space → OrbitTurnPrices Q P ∧
          ∀ {U : Canonical.UpperClock.Data S.design
            (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
            {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
            {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
            (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
            (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
            F.radial = RadialRegistration.factor S.core bnd →
            ∀ {L b}, SmallSignal L b →
            let ops := RadialRegistration.operating S.core o
            let f := D.factors F p ops
            ResponseActiveSteps S Z Q D.e f completedSectors L b ∧
            BroadFarSteps S.design.windows δ S.blocks.a D.e (D.background F p ops) f
              completedSectors L b (fun _ _ => True) ∧
            HighSignedEndpoints S.design.windows δ S.blocks.a G D F p ops L b ∧
            BroadActiveSteps S Z Q D.e (D.background F p ops) f completedSectors L b :=
  @(trial_proof% high_active_prices [
    EinsteinStages ↦ Aperture.Stages, ChosenTrial ↦ Aperture.Trial,
    HighTrialAngular ↦ Aperture.Angular, HighSolvedArc ↦ Aperture.SolvedArc,
    high_solved_menu ↦ high_aperture_menu, high_selected_endpoints ↦ high_aperture_endpoints])

end QG.Scalar.Fields
