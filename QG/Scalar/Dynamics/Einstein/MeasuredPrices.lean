import QG.Scalar.Dynamics.Einstein.MeasuredDelays
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitActive

/-! II motion and response. Use the signed solution and its laboratory
image at unit strength and at shrinking strength on one measured cut. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

set_option backward.isDefEq.respectTransparency false in
/-- Select the scale and widths before the windows, then the three
slab caps before both clocks and the laboratory distance before the
physical word. All reached tests use the same selected bank. -/
theorem eventually_measured_steps (c : Constants) :
    ∃ a₀ > (0:ℝ), a₀ ≤ openingScaleCap c ∧
    ∃ width : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ width j) ∧
    ∀ {n : ℕ} (cube : WickVertexCubeFamily n), ∀ᶠ j₀ : ℕ in atTop,
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (trial : ChosenTrial S.fit completedSectors b widths C),
      S.blocks.a ≤ a₀ → (∀ᶠ j in atTop, b j ≤ j) →
      (∀ᶠ j in atTop, highConeFloor c j ≤ widths j) → HighTrialAngular S.design trial.stages →
    ∃ r₁ > (0:ℝ), ∃ δ₁ > (0:ℝ), ∃ τ₁ > (0:ℝ),
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon),
      r₀ ≤ r₁ → cap ≤ δ₁ → horizon ≤ τ₁ →
    ∀ {visible : ℕ} {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      ∀ {E : ScheduleInputs} {cost ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j},
      (∀ j, width j ≤ ℓ j) →
      WindowTests E (newtonWindowCost cost
        (QG.Scalar.Integration.Marked.measuredRate c C widths (Radiation.broadThinJointCost widths
          (orbitCalibrationCost c hℓ)) S.blocks.a b))
        S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows →
      (∀ᶠ t : ℝ in atTop, Radiation.rareReturn_scheduledClosing_stageThreshold
        (S.design.windows.stage t) ≤ t) →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    ∀ s : Schedule, ∃ space : ℕ → ℝ,
    ∀ {first : ℕ} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), space ≤ d →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        (rad : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ {σ : ℝ}, 0 < σ → 4*c.hbar ≤ σ^2 →
      ∀ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
          (einsteinTable c ℓ hℓ))
        {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
        (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert),
      F.radial = RadialRegistration.factor S.core rad → F.particle.map = cal.particle.map →
      MeasuredSteps word D F p (RadialRegistration.operating S.core o) := by
  obtain ⟨a,ha,hOpen,width,hw,ready⟩ := eventually_measured_delays c
  refine ⟨a,ha,hOpen,width,hw,?_⟩
  intro n cube
  filter_upwards [ready cube] with j₀ choose
  intro A S b widths C trial hScale slow wide angular
  obtain ⟨r,hr,d,hd,t,ht,applyAt⟩ := choose S trial hScale slow wide angular
  refine ⟨r,hr,d,hd,t,ht,?_⟩
  intro r₀ cap horizon D₀ hRadius hCap hTime
  exact applyAt D₀ hRadius hCap hTime S trial ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩ angular

end QG.Scalar.Dynamics.Einstein
