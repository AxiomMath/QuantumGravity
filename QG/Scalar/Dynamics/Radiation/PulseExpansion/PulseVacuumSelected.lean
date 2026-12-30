import QG.Scalar.Dynamics.Radiation.Counting.PulseBounded
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseVacuumOriented
import QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledMarked
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListFixedPrices

/-! Scalar-list law on the selected field from the inner free-clock comparison. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral Canonical

open ScalarModel.BH Witness QG.Approximation
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants operating)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
open private rareReturn_scheduledClosing_factors_halfOrder from QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledMarked

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

section Factors

variable
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (grants : Grants)
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)

private theorem rare_of_factors_low :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let op := operating S F ps grants CalibrationFit.final
    let w := D.field F plans.1 op
    let e := D.background F plans.1 op
    QG.Scalar.Integration.LowSectorIdentities F →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    (∀ v, finiteCount (RadialRegistration.base c) 2 v → V.map v = v) →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    PulseComparisons w e →
    InnerBounds (D.final F plans.1 op) (lateShear c) completedSectors whiteBasis Z.inner.map →
    ScalarPulseComparison w e completedSectors Z.inner.map →
    ∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b := by
  intro P F plans op w e low hPaid hLate fix hOuter pulses
    hZ motion d r hd hr hscalar L b hSmall hs
  let x := D.final F plans.1 op
  let f := D.factors F plans.1 op
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 op
  have hCal := QG.Scalar.Integration.RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps grants rfl rfl
  have hPrescription : LowerClockPrescription radial.low :=
    (rareReturn_registered_radial_lowerGain S rad F rfl plans.1 op).2.1
  obtain ⟨d₀, hd₀, hForward, hReverse⟩ :=
    closingList_registered_radial_homogeneous hCal.core hCal.generator radial hPrescription
  obtain ⟨reg, lowIdentity⟩ := S.registeredLowIdentity cal rad F.regular F.placement F.binding F.clockRotation
    F.occupied F.emission m k op (operating S F ps grants CalibrationFit.stopped)
  have hAssigned : Assigned x f := reg.1.2.2
  have hFactors : FactorBounds f := reg.2.1
  have hParticle (v : x.H.E) (hv : boundedEnergy x 1 v) :
      f.particle v = v ∧ f.particle.symm v = v := hCal.fixed v (Or.inr (Or.inl hv))
  let gap := rareReturn_scheduledClosing_gapCut c S.design.windows j₀ Z.window.d
  let p₀ := RadialRegistration.atCut F plans.1 op S.core.fullSignedPackets
  let pack : Packets x := ⟨p₀.inject,p₀.same,p₀.others,p₀.measure,p₀.coarea⟩
  have hGen : GeneratorLaw pack collision true := hCal.generator
  have hEnds : RadialGroup.RadialEnds f := hCal.ends
  have hCap := rareReturn_outgoing_outer_fixes_low_energy
    (x := RadialRegistration.base c) completedSectors rfl Q.map hOuter (half_lt_self (planck_pos c))
  refine closingList_rare_of_installed_moderate w e completedSectors rfl hAssigned hFactors lowIdentity
    (lateShear c) whiteBasis rfl one_pos hd₀ hParticle hForward hReverse ?_ ?_ ?_ hSmall hs hd
    hscalar hr
  · intro L' b' hL' hs' d' hd' _
    exact pulses.prices (lateShear c) completedSectors whiteBasis rfl rfl
      hAssigned hFactors hL' (boundedCounts_of_tendsto hs') hd'
  · intro L' b' hsmall' hs' t z hz r' hr'
    exact (pulses hsmall'.1 (boundedCounts_of_tendsto hs') t z hz hr').imp fun _ h => h.1
  intro L' b' hsmall' hs' t z hz hScalar r' hr' hRange hQuiet
  have hOpen := rareReturn_scheduledClosing_factors_halfOrder S cal rad Z Q V
    binding clock occupied emission m k ps grants low hPaid hLate fix
    (half_pos (planck_pos c)) hCap z hz hScalar t L' hsmall'.1
  have hPair := softReadout_pair_of_registration S rad F rfl plans.1 op hCal Z.inner.map hZ.ends
    gap rareReturn_scheduledClosing_stageThreshold rareReturn_scheduledClosing_stageThreshold_three
    rareReturn_scheduledClosing_stageThreshold_grow
    (rareReturn_scheduledClosing_gapCut_threshold Z hLate hPaid) t z hz hScalar
  exact scalarPulse_oriented_of_comparison w e (lateShear c) completedSectors whiteBasis rfl hAssigned
    hGen hEnds (fun v hv => (hParticle v hv).1) Z.inner.map hZ motion t z hz hScalar
    hr' hsmall' hs' hRange gap hQuiet hOpen hPair

end Factors

variable
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)} (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (grants : Grants)
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)

/-- At the registration the stage payment supplies the filtered opening and its spectral
readout, and the two ends and the signed clock apply to the same inner word. The Stone
window covers all smaller strengths. -/
theorem rare_of_selected_low :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let op := operating S F ps grants CalibrationFit.final
    let w := D.field F plans.1 op
    let e := D.background F plans.1 op
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    (∀ v, finiteCount (RadialRegistration.base c) 2 v → V.map v = v) →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    PulseComparisons w e → ClosingShift w →
    InnerBounds (D.final F plans.1 op) (lateShear c) completedSectors whiteBasis Z.inner.map →
    ScalarPulseComparison w e completedSectors Z.inner.map →
    ∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b := by
  intro P F plans op w e paid late fix outer pulses _shift
  exact rare_of_factors_low S cal rad Z Q V F.binding F.clockRotation F.occupied F.emission
    m k ps grants D (M.cover H P) paid late fix outer pulses

/-- Specialize the low placement identity from a principal enclosure. -/
theorem rare_of_selected_comparison :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let op := operating S F ps grants CalibrationFit.final
    let w := D.field F plans.1 op
    let e := D.background F plans.1 op
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (QG.Scalar.Integration.finalCut F plans.1 op)
        (QG.Scalar.Integration.registeredFactors F plans.1 op) J₀},
    FieldPrincipalEnclosure clock →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    PulseComparisons w e → ClosingShift w →
    InnerBounds (D.final F plans.1 op) (lateShear c) completedSectors whiteBasis Z.inner.map →
    ScalarPulseComparison w e completedSectors Z.inner.map →
    ∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b := by
  intro P F plans op w e hPaid hLate J₀ clock enclosure
  exact rare_of_selected_low S cal rad Z Q V M H m k ps grants D hPaid hLate enclosure.low

/-- Apply the same spectral identification to differentiated inner words. -/
theorem rare_of_selected_inner_pulses :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let op := operating S F ps grants CalibrationFit.final
    let w := D.field F plans.1 op
    let e := D.background F plans.1 op
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (QG.Scalar.Integration.finalCut F plans.1 op)
        (QG.Scalar.Integration.registeredFactors F plans.1 op) J₀},
    FieldPrincipalEnclosure clock →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    PulseComparisons w e → ClosingShift w →
    InnerBounds (D.final F plans.1 op) (lateShear c) completedSectors whiteBasis Z.inner.map →
    ScalarPulseMotion e (lateShear c) completedSectors whiteBasis Z.inner.map →
    ∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b := by
  intro P F plans op w e hPaid hLate J₀ clock enclosure hOuter pulses shift
    hZ motion d r hd hr hscalar L b hSmall hs
  let x := D.final F plans.1 op
  let f := D.factors F plans.1 op
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plans.1 op
    (QG.Scalar.Integration.registeredFactors F plans.1 op) rfl rfl).1.2.2
  exact rare_of_selected_comparison S cal rad Z Q V M H m k ps grants D hPaid hLate enclosure
    hOuter pulses shift hZ (motion.comparison rfl hAssigned hZ) hd hr hscalar hSmall hs

end QG.Scalar.Dynamics.Radiation
