import QG.Scalar.Dynamics.Radiation.Counting.QuietPrices
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRarePhysical
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRarePhysicalPulse
import QG.Scalar.Fields.Returns.Laws.RadiationAssembly

/-! Assemble both bounded-count laws and the all-rates scalar limit
from the same two-kick data and the signed compensated clock. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral Canonical

variable {c : Constants} {x : Realized c}

/-- Cost of the residual clock about the canonical single less the
carried ordinary drift. Use the joint scale of the single and pair. -/
def PulseClock (w : Field x) (e : Canonical.Background x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) : Prop :=
  ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)), ScalarOnly (amplitude c.hbar z) →
    ∀ {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    {L b : ℕ → ℝ}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
    ∃ (C : ℝ) (I ε : ℕ → ℝ), subpower atTop L I 0 ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let s := countScale L b n
        let centre := closingList_clockCentre A S z T (L n) (b n) (closingList_pulseSingle S hr.1)
        x.F.energy.graphBound (1/2) (closingList_clockResidual w A S B z hz T (L n) (b n) centre)
          (C*s^2 + |I n| * (|b n|/L n + |b n| * s) + |ε n| * (|b n| + |s|))

/-- The full scalar-list clause, including arbitrarily small nonzero strengths. -/
theorem rare_of_oriented_pulses (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    {f : Factors x} (hAssigned : Assigned x f) (hFactors : FactorBounds f)
    (hLow : lowIdentity x.F.energy (spectralComparison x))
    {a d₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hParticle : ∀ v, boundedEnergy x a v → f.particle v = v ∧ f.particle.symm v = v)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hPulse : PulseComparisons w e) (hShift : ClosingShift w)
    (hOriented : ∀ (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
      ScalarOnly (amplitude c.hbar z) → ∀ {r : Amp}, Canonical.ReturnWave e (closingPulse c t z hz) r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
        ClosingListPulseOriented w S (closingPulse c t z hz) r L b)
    {d : History} {r : Amp} (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (hsd : scalarList c d) {L b : ℕ → ℝ} (hSmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop (𝓝 0)) : Rare w d r L b := by
  refine closingList_rare_of_installed_pulses w e S hF hAssigned hFactors hLow A B hx
    ha hd₀ hParticle hRadial hRadialInv ?_ ?_ ?_ hSmall hs hd hsd hr
  · intro L' b' hL' hs' d' hd' _
    exact quietPrices_of_pulses w e S hF hPulse hShift hL' hs' hd'
  · intro L' b' hsmall hs' t z hz r' hr'
    exact (hPulse hsmall.1 (boundedCounts_of_tendsto hs') t z hz hr').imp fun _ h => h.1
  · intro L' b' hsmall hs' t z hz hscalar r' hr'
    exact hOriented t z hz hscalar hr' hsmall hs'

open ScalarModel.BH Witness QG.Approximation
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants operating)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

variable {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)} (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (grants : Grants)
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- The arbitrary list on the smaller cut uses the very same lower clock, particle
registration, two filters and marked rows as the scalar pulse. -/
theorem rare_of_selected_pulse_clock :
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
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    PulseComparisons w e → ClosingShift w →
    PulseClock w e (lateShear c) completedSectors whiteBasis →
    ∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b := by
  intro P F plans op w e hPaid hLate J₀ clock enclosure R hR hSquare hOuter pulses shift
    clockPrice d r hd hr hscalar L b hSmall hs
  let x := D.final F plans.1 op
  let f := D.factors F plans.1 op
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 op
  have hCal := QG.Scalar.Integration.RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps grants rfl rfl
  have hPrescription : LowerClockPrescription radial.low :=
    (rareReturn_registered_radial_lowerGain S rad F rfl plans.1 op).2.1
  obtain ⟨d₀, hd₀, hForward, hReverse⟩ :=
    closingList_registered_radial_homogeneous hCal.core hCal.generator radial hPrescription
  obtain ⟨reg,low⟩ := S.registeredLowIdentity cal rad F.regular F.placement F.binding F.clockRotation
    F.occupied F.emission m k op (operating S F ps grants CalibrationFit.stopped)
  have hAssigned : Assigned x f := reg.1.2.2
  have hFactors : FactorBounds f := reg.2.1
  have hParticle (v : x.H.E) (hv : boundedEnergy x 1 v) :
      f.particle v = v ∧ f.particle.symm v = v := hCal.fixed v (Or.inr (Or.inl hv))
  refine rare_of_oriented_pulses w e (lateShear c) completedSectors whiteBasis rfl rfl
    hAssigned hFactors low one_pos hd₀ hParticle hForward hReverse pulses shift ?_ hd hr hscalar hSmall hs
  intro t z hz hscalar' r' hr' L' b' hsmall' hs'
  exact closingList_rareOriented_of_markedClock S cal rad Z Q V M H m k ps grants D
    hPaid hLate enclosure hR hSquare hOuter t z hz hscalar' hr' hsmall' hs'
    (clockPrice t z hz hscalar' hr' hsmall' hs')

end QG.Scalar.Dynamics.Radiation
