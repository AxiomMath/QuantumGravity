import QG.Scalar.Fields.Newton.Cubic.HighOrbitTime
import QG.Scalar.Integration.Experiments.RegisteredMeasuredPrices
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInverse
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinJoint

/-! `sp:II:dy:calibration`. The time reading on a reached exit and both inverse calibration
arcs use the measured windows and the same registration. The price also covers the
thin-interval test. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Witness QG.Approximation
open Scattering Scattering.ParticleCalibration QG.Scalar.Laboratory Radiation
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

/-- The physical shell scale fixes one radius for the time reading and both
calibrations before the installed trial and delays are selected. -/
theorem orbit_observation_before_delays (c : Constants) :
    ∃ width : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ width j) ∧
    ∀ {a : ℝ}, 0 < a → a ≤ highConeCap c → ∃ R > (0:ℝ),
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A), S.blocks.a = a →
    ∀ {bits : ℕ → ℕ} {w : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors bits w C),
      TrialOnsets S.design.windows → (∀ᶠ j in atTop, bits j ≤ j) →
      (∀ᶠ j in atTop, highConeFloor c j ≤ w j) →
    ∀ {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}, (∀ j, width j ≤ ℓ j) →
    ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost (QG.Scalar.Integration.Marked.measuredRate c C w
        (broadThinJointCost w (orbitCalibrationCost c hℓ)) S.blocks.a bits))
        S.design.windows S.blocks.trialPower →
    ∀ {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), D.e.radius ≤ R →
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
      (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      F.radial = RadialRegistration.factor S.core bnd →
    ∀ {σ : ℝ} (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ)),
      0 < σ → 4*c.hbar ≤ σ^2 → F.particle.map = cal.particle.map →
    ∀ P : (ℕ → ℝ) → (ℕ → Amp) → Prop, let ops := RadialRegistration.operating S.core o
      OrbitObservation (D.background F p ops) (D.factors F p ops) (lateShear c) completedSectors P := by
  obtain ⟨ρ,hρ,width,hw,calibrate⟩ := orbit_calibration_limit c
  refine ⟨width,hw,?_⟩
  intro a ha haCap
  obtain ⟨R,hR,time⟩ := high_orbit_time_before_delays c ha haCap
  refine ⟨min ρ R,lt_min hρ hR,?_⟩
  intro A S hScale bits w C trial onsets slow wide ℓ hℓ hWidth E cost windows U r₀ cap horizon D hRadius
    axes m F p o bnd hU hRad σ cal hσ hLarge hParticle P ops
  let prior := newtonSignedRate c C w S.blocks.a bits
  let rate := highSignedRate c C w S.blocks.a bits prior
  let joint := QG.Scalar.Integration.Marked.measuredRate c C w (broadThinJointCost w (orbitCalibrationCost c hℓ))
    S.blocks.a bits
  have signed := (QG.Scalar.Integration.Marked.measured_windows windows).1
  have raw : OrbitTime (D.background F p ops) (D.factors F p ops) (lateShear c) completedSectors P :=
    time S hScale trial onsets slow wide D F p o bnd hU hRad (hRadius.trans (min_le_right _ _)) signed
      (old := prior) (.of_forall fun _ => le_abs_self _) P
  have pay (j : ℕ) : highStageRate rate (orbitCalibrationCost c hℓ) j ≤ |joint j| :=
    ((broad_thin_joint trial.width slow rate (orbitCalibrationCost c hℓ)).1 j).trans (le_abs_self _)
  have small : D.e.bound * D.e.small ≤ ρ :=
    D.interior.le.trans ((min_le_left _ _).trans (hRadius.trans (min_le_left _ _)))
  have arcs : OrbitCalibrationLimit S.design.windows S.blocks.trialPower
      (einsteinTable c ℓ hℓ) (D.e.bound * D.e.small) :=
    calibrate hℓ hWidth cal windows (old := rate) (.of_forall pay) _ small
  intro L x v hL
  exact orbit_calibration_observation cal hσ hLarge windows (old := rate)
    (.of_forall fun j => (orbit_calibration_cost_dominates c hℓ rate j).trans (pay j))
    D F p ops hParticle (P := P) arcs raw (p := x) (v := v) hL

/-- Calibration widths precede all stages. The positive time-observation
radius is selected at the physical shell scale before testing a slab. -/
theorem orbit_measured_observation (c : Constants) :
    ∃ ρ > (0:ℝ), ∃ width : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ width j) ∧
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A), S.blocks.a ≤ highConeCap c →
    ∃ R > (0:ℝ), ∀ {bits : ℕ → ℕ} {w : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors bits w C),
      TrialOnsets S.design.windows → (∀ᶠ j in atTop, bits j ≤ j) →
      (∀ᶠ j in atTop, highConeFloor c j ≤ w j) →
    ∀ {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}, (∀ j, width j ≤ ℓ j) →
    ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost (QG.Scalar.Integration.Marked.measuredRate c C w
        (broadThinJointCost w (orbitCalibrationCost c hℓ)) S.blocks.a bits))
        S.design.windows S.blocks.trialPower →
    ∀ {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), r₀ ≤ ρ → r₀ ≤ R →
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
      (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      F.radial = RadialRegistration.factor S.core bnd →
    ∀ {σ : ℝ} (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ)),
      0 < σ → 4*c.hbar ≤ σ^2 → F.particle.map = cal.particle.map →
    ∀ P : (ℕ → ℝ) → (ℕ → Amp) → Prop, let ops := RadialRegistration.operating S.core o
      OrbitObservation (D.background F p ops) (D.factors F p ops) (lateShear c) completedSectors P := by
  obtain ⟨ρ,hρ,_,_,_⟩ := orbit_calibration_limit c
  obtain ⟨width,hw,observe⟩ := orbit_observation_before_delays c
  refine ⟨ρ,hρ,width,hw,?_⟩
  intro A S ha
  obtain ⟨R,hR,use⟩ := observe S.blocks.a_pos ha
  refine ⟨R,hR,?_⟩
  intro bits w C trial onsets slow wide ℓ hℓ hWidth E cost windows U r₀ cap horizon D _ hRadius
  exact use S rfl trial onsets slow wide hWidth windows D (D.radius_le.trans hRadius)

end QG.Scalar.Dynamics.Einstein
