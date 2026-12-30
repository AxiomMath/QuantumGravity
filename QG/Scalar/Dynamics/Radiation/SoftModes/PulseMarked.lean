import QG.Scalar.Dynamics.Radiation.SoftModes.PulseColour
import QG.Scalar.Dynamics.Radiation.Counting.SharpSelectedReturns
import QG.Scalar.Integration.Experiments.RegisteredMarkedSquare
import QG.Scalar.Integration.Experiments.RegisteredPrincipalSquare

/-! One marked selection for the two halves of the signed first wait. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Spectral
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredEnergyOrigin (Probe Grants operating)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The square used in the tail replacement is fixed before the
marked index. The principal enclosure is taken before chart restriction. -/
theorem eventually_marked_prefix_square {c : Constants} {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
      (A : Marked.Opening O) (H : A.Bounds) (P : PrincipalFactors c)
      {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan (A.family H P).finalLaws axes m)
      (o : OperatingData completedHilbert) {J : ℝ}
      (clock : Canonical.BH.HighClock (finalCut (A.family H P) p o)
        (registeredFactors (A.family H P) p o) J) (E : FieldPrincipalEnclosure clock),
      let Z := RegisteredClockBlocks.ofClock (A.family H P) p o clock
      N ≤ clock.s.floor → Z.OnCarrier P.placement → O.Q = Z.Q P.placement.map →
      RegisteredEmission.PhysicalTuples (elementaryInputs c).witness C₀ N A.generators.generators →
      R^2 ≤ J → (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported (elementaryInputs c).witness u
        (fun _ k _ => R^2 ≤ ∑ i, frequency c (k i)^2)) →
      RareReturnPrefixSquareFixation (A.family H P) R := by
  filter_upwards [Marked.eventually_late_square c R hR] with N hN
  intro τ C₀ S T O A H P axes m p o J clock E Z hf carrier head tuples hJ reserve v hv
  have hLate := (hN A H P (Z := Z) hf carrier head tuples hv).2.2.2.2.1
  have hPlace : (A.family H P).placement.map v = v :=
    SquareCap.placement (v := v) E hJ reserve hv
  exact (congrArg (A.family H P).placement.map hLate).trans hPlace

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

/-- Both spectral parts, the true entrance and the inverse dilation are
those of the physical registered pulse on D's restricted field. -/
theorem pulse_colour_wait_of_selectedOpening :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G CalibrationFit.final
    let x := D.final F plans.1 op
    RegisteredProductOrders F →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map z = z) →
    ∀ {f : Amp}, Annular f → ∀ {L b : ℕ → ℝ}, Tendsto L atTop atTop → BoundedCounts L b →
      PulseColourWait x completedSectors (lateShear c) whiteBasis Z.inner.map Q.map
        (D.factors F plans.1 op).radial f L b := by
  intro P F plans op x hOrders R hR hFix hOuter f hf L b hL hb
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  exact pulse_colour_wait_of_registration S rad F rfl hOrders plans.1 op cube
    (RegisteredSplitting.ramp c) Z.window (RegisteredSplitting.profile_spec c).1
    (RegisteredSplitting.profile_edges c).1 (RegisteredSplitting.profile_edges c).2
    Z.start Z.scheduled.cap_bound Z.inner Q.map Z.rotation rfl hOuter
    (lateShear c) whiteBasis hf hR hFix L b hL hb hCal

end QG.Scalar.Dynamics.Radiation
