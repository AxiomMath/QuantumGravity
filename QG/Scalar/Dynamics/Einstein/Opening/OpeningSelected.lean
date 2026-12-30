import QG.Scalar.Dynamics.Einstein.Rotations.MiddleTransfer
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCompact
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRanges
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPhysicalFixation
import QG.Scalar.Dynamics.Einstein.Opening.OpeningBranches
import QG.Scalar.Dynamics.Einstein.MovingFrames.SoftSelected

/-! The three thresholds of the Newton word and the final marked floor
at the common, calibrated opening of the restricted chart. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Scattering Fields QG.Spectral QG.Approximation
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open QG.Geometry (freeEnergy)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

open QG.Scalar.Integration QG.Scalar.Laboratory Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEmission (PhysicalTuples)
open QG.Scalar.Integration.RegisteredClockBlocks (ofClock)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option backward.isDefEq.respectTransparency false in
theorem eventually_relative_factors {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      S.blocks.a ≤ openingScaleCap c →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows →
      (∀ᶠ t : ℝ in atTop, Radiation.rareReturn_scheduledClosing_stageThreshold
        (S.design.windows.stage t) ≤ t) →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    let j := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ s : Schedule,
      (∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k)) →
    ∃ space₀ : ℕ → ℝ, ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), space₀ ≤ d →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (rad : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ)),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    ∀ (binding clock occupied emission V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
      let F := P.extend binding clock occupied emission
      let p := (QG.Scalar.Integration.registeredPlans F m k).1
      let o := operating S F ps G .final
      NewtonLowSquare (D.factors F p o) completedSectors j →
      RegisteredCutOrders (D.final F p o) →
      RelativeEnergy (D.field F p o) := by
  filter_upwards [opening_compact_rms c cube,opening_branches c cube] with visible allStages tests
  filter_upwards [allStages,tests] with j₀ allWords branches
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hδ ha E cost rate windows onsets pay
    motion rotation D j s schedule
  obtain ⟨space₀,test⟩ := branches S Y hδ onsets pay rotation s schedule
  refine ⟨space₀,?_⟩
  filter_upwards [allWords D₀ S trial Y hδ windows rotation s,opening_physical_fixation c S,test]
    with first compact fixation applyTest
  intro d d' shell word hSpace U rad hU σ ℓ hℓ cal Q
  obtain ⟨arcs,_,turn⟩ := applyTest word hSpace
  intro binding clock occupied emission V m k ps G P F p o low orders
  obtain ⟨fix,outer⟩ := fixation word
  have hFix := Radiation.rareReturn_outgoing_outer_fixes_low_energy
    (x := D.final F p o) completedSectors rfl Q.map outer (half_lt_self (planck_pos c))
  let radial := rareReturnRegisteredRadial S rad F rfl p o
  have gain : AppliedLowerGain radial completedSectors (1/2) 0 0 :=
    (rareReturn_registered_radial_lowerGain S rad F rfl p o).2.2 (by norm_num) (by norm_num) 0 0
  have ht : TinyRange (D.field F p o) D.s := fun _ z =>
    tiny_relative_on_slab D F p o radial gain cube (RegisteredSplitting.ramp c)
      (RegisteredSplitting.profile_spec c).1 (RegisteredSplitting.profile_edges c).1
      (RegisteredSplitting.profile_edges c).2 Z.window Z.start Z.scheduled.cap_bound
      Z.inner.map Z.rotation Q (half_pos (planck_pos c)) hFix rfl (Barriers.threshold_pos c _) low z
  have soft := (soft_prices_factors D S cal rad Z binding clock occupied emission Q V m k ps G).2.1
  exact relativeEnergy_of_opening S word trial rad D F p o ha hU rfl rfl orders low ht soft fix
    (compact word arcs rad hU F rfl rfl p o orders low)
    (opening_inner Y rotation hδ S.fit.region.a_pos) turn

set_option backward.isDefEq.respectTransparency false in
/-- The compact, tiny and rotating comparisons only use the square test
and the spectral orders. These can be supplied on the original blocks. -/
theorem eventually_relative_word {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      S.blocks.a ≤ openingScaleCap c →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows →
      (∀ᶠ t : ℝ in atTop, Radiation.rareReturn_scheduledClosing_stageThreshold
        (S.design.windows.stage t) ≤ t) →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    let j := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ s : Schedule,
      (∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k)) →
    ∃ space₀ : ℕ → ℝ, ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), space₀ ≤ d →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (rad : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ)),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    ∀ {N : ℕ} {τ : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
      (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
      (V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
      let F := M.family H P
      let p := (QG.Scalar.Integration.registeredPlans F m k).1
      let o := operating S F ps G .final
      NewtonLowSquare (D.factors F p o) completedSectors j →
      RegisteredCutOrders (D.final F p o) →
      RelativeEnergy (D.field F p o) := by
  filter_upwards [eventually_relative_factors c cube] with visible stages
  filter_upwards [stages] with j₀ atWord
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hδ ha E cost rate windows onsets pay
    motion rotation D j s schedule
  obtain ⟨space, applyWord⟩ := atWord D₀ S trial Y hδ ha windows onsets pay rotation s schedule
  refine ⟨space, ?_⟩
  filter_upwards [applyWord] with first selected
  intro d d' shell word hd U rad hU σ ℓ hℓ cal Q N τ sched T O M H V m k ps G P F p o low orders
  exact selected word hd rad hU cal F.binding F.clockRotation F.occupied F.emission V m k ps G low orders

set_option backward.isDefEq.respectTransparency false in
/-- Choose the marked floor before the schedule and the fitted resolution.
One distance threshold supplies the compact RMS and both outer rotations
including the transition between the subtraction and exclusion thresholds. -/
theorem eventually_relative_selected {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      S.blocks.a ≤ openingScaleCap c →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows →
      (∀ᶠ t : ℝ in atTop, Radiation.rareReturn_scheduledClosing_stageThreshold
        (S.design.windows.stage t) ≤ t) →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    let j := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ᶠ N : ℕ in atTop, ∀ s : Schedule,
      (∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k)) →
    ∃ space₀ : ℕ → ℝ, ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), space₀ ≤ d →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (rad : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ)),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    ∀ {τ C₀ : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
      (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
      (V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
      let F := M.family H P
      let p := (QG.Scalar.Integration.registeredPlans F m k).1
      let o := operating S F ps G .final
      let X := QG.Scalar.Integration.finalCut F p o
      let f := QG.Scalar.Integration.registeredFactors F p o
      ∀ {J₁ : ℝ} (d : Canonical.BH.HighClock X f J₁) (E : FieldPrincipalEnclosure d),
      N ≤ d.s.floor → (ofClock F p o d).OnCarrier V → O.Q = (ofClock F p o d).Q V.map →
      PhysicalTuples (elementaryInputs c).witness C₀ N M.generators.generators → j/2 ≤ J₁ →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported (elementaryInputs c).witness u
        (fun _ k _ => j/2 ≤ ∑ i, frequency c (k i)^2)) →
      RegisteredCutOrders (D.final F p o) →
      RelativeEnergy (D.field F p o) := by
  filter_upwards [eventually_relative_word c cube] with visible stages
  filter_upwards [stages] with j₀ atWord
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hδ ha E cost rate windows onsets pay
    motion rotation D j
  filter_upwards [D.eventually_newtonSquare] with N square
  intro s schedule
  obtain ⟨space,h⟩ := atWord D₀ S trial Y hδ ha windows onsets pay rotation s schedule
  refine ⟨space,?_⟩
  filter_upwards [h] with first selected
  intro d d' shell word hd U rad hU σ ℓ hℓ cal Q τ C₀ sched T O M H V m k ps G P F p o X f
    J₁ high enclosure floor carrier head tuples threshold supported orders
  exact selected word hd rad hU cal M H V m k ps G
    (square M H P p o high enclosure floor carrier head tuples threshold supported) orders

end QG.Scalar.Dynamics.Einstein
