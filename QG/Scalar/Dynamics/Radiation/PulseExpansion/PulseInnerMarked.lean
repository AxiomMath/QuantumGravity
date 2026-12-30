import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerAll
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseMarked
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerOccupation

/-! The ideal two-colour pulse on the selected smaller chart. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Spectral
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (factor Calibrated Selection)
open RegisteredEnergyOrigin (Probe Grants operating)

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The comparison data used at bounded and vanishing counts. All
estimates use the same inner rotation in the cut coordinates. -/
structure InnerBounds {c : Constants} (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (Z : Unitary x.H x.H) : Prop where
  vacuum : Z S.vac = S.vac
  ends : InnerEnds x Z
  clock : SoftClockBound x Z
  wait : ∀ {f : Amp}, Annular f → ∀ {L b : ℕ → ℝ}, Tendsto L atTop atTop → BoundedCounts L b →
    PulseInnerWait x A S B Z f L b

private theorem inner_bounds_registered {c : Constants} {collision : CollisionData}
    (selection : Selection c collision)
    {upper : Canonical.UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c))
    (hRadial : F.radial = factor selection.core rb)
    {axes : WeightedAxes} {orders : ℕ → ℕ} (plan : CutPlan F.finalLaws axes orders)
    (o : OperatingData completedHilbert)
    {N : ℕ} (K : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hStart : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (Z : FactorMap (elementaryBoundary c))
    (Uo : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation K ramp ρ completedSectors Z.map)
    (hReg : F.regular.map = Z.map.trans Uo)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Uo z = z)
    (A : Shear c) (B : WhiteBasis)
    {J₀ : ℝ} (hJ : 0 < J₀) (hFix : RareReturnPrefixSquareFixation F J₀)
    {pack : Packets (QG.Scalar.Integration.finalCut F plan (RadialRegistration.operating selection.core o))}
    {start : ℝ}
    (hCal : Calibrated pack collision (QG.Scalar.Integration.registeredFactors F plan (RadialRegistration.operating selection.core o))
      selection.design.windows start) :
    let ops := RadialRegistration.operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    InnerBounds x A completedSectors B Z.map := by
  intro ops x
  let factors := QG.Scalar.Integration.registeredFactors F plan ops
  have hAssigned : Assigned x factors :=
    (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds factors :=
    F.controlsAt (cutPowerCore c) ops plan.registeredApproximation
  have hMass : 0 < c.mass := planck_pos c
  obtain ⟨d₀,hd₀,hPrefix⟩ := rareReturn_outgoing_selected_prefix_low_energy F hJ hFix
  have hLow : ∀ v, boundedEnergy x (c.mass/2) v → Uo v = v :=
    rareReturn_outgoing_outer_fixes_low_energy (x := x) completedSectors rfl Uo hOuter
      (half_lt_self hMass)
  have hClock : SoftClockBound x Z.map :=
    soft_clock_of_registration selection rb F hRadial plan o K ramp windows hStart Z Uo
      hZ hReg hJ hFix hOuter
  refine ⟨rareReturn_closing_colour_fixes_vacuum K ramp windows completedSectors Z.map hZ,
    ?_,hClock,?_⟩
  · exact inner_ends_of_low_fixation (x := x) (f := factors)
      K ramp hρ hρ₀ hρ₁ windows hStart hCap completedSectors rfl Z.map Uo hZ hAssigned
      hReg hd₀ (half_pos hMass) hPrefix hLow (fun v hv => (hCal.fixed v (Or.inr (Or.inl hv))).1)
  intro f hf L b hL hb
  refine pulse_inner_wait_of_entry (x := x) A completedSectors rfl B hf Z.map hClock hL hb ?_
  exact rareReturn_outgoing_registered_entry_dyad (x := x) (factors := factors)
    K ramp hρ hρ₀ hρ₁ windows hStart hCap completedSectors rfl Z.map Uo hZ hAssigned hBounds
    hReg hCal hd₀ (half_pos hMass) hPrefix hLow hL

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

/-- The square floor and Q's ultrasoft fixation are sufficient for both
signed ends and the two strength ranges on the actual first kick. -/
theorem innerBounds_of_selectedOpening :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G CalibrationFit.final
    let x := D.final F plans.1 op
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ z : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n z p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map z = z) →
    InnerBounds x (lateShear c) completedSectors whiteBasis Z.inner.map := by
  intro P F plans op x R hR hFix hOuter
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have h := inner_bounds_registered S rad F rfl plans.1 op cube
    (RegisteredSplitting.ramp c) Z.window (RegisteredSplitting.profile_spec c).1
    (RegisteredSplitting.profile_edges c).1 (RegisteredSplitting.profile_edges c).2
    Z.start Z.scheduled.cap_bound Z.inner Q.map Z.rotation rfl hOuter
    (lateShear c) whiteBasis hR hFix hCal
  refine ⟨h.vacuum, h.ends, h.clock, ?_⟩
  intro f hf L b hL hb
  exact h.wait hf hL hb

end QG.Scalar.Dynamics.Radiation
