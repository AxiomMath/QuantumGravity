import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadExtractExit
import QG.Scalar.Dynamics.Radiation.Counting.SharpTrueEnergyMarked
import QG.Scalar.Dynamics.Radiation.Counting.SharpSelectedReturns
import QG.Scalar.Dynamics.Radiation.Counting.PulseLaws

/-! Apply the closing-list reductions at the marked realization. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
open RegisteredEnergyOrigin (Probe Grants operating)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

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
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

set_option quotPrecheck false in
local notation "E₀" => (elementaryBoundary c).boundary.fock.energy

private theorem selected_pulse_laws_clock
    (particle : ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    Canonical.SharpReturns w e →
    ∀ (_hPulse : PulseComparisons w e) (_hShift : PhysicalShift w),
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b) →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        ((∃ a : ℕ, 128 ≤ a ∧ ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16 : ℝ)/a)) ∨
          (subpower atTop L (fun n => |b n|⁻¹) 0 ∧
            (Tendsto (fun n => (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ)))
                atTop (𝓝 0) ∨
              (∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
                ε ≤ (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ)))))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y grad fit,
          FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedChargePrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedMomentPrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit) →
    Canonical.Radiation w e := by
  intro P F plans op f w e hSharp pulse shift rare large
  let x := D.final F plans.1 (op .final)
  obtain ⟨reg, low⟩ := S.registeredLowIdentity cal rad F.regular F.placement F.binding F.clockRotation
    F.occupied F.emission m k (op .final) (op .stopped)
  refine radiation_of_closing_estimates w e completedSectors rfl low hSharp ?_ ?_ rare
  · intro d r hd hr L b hs hb
    exact closingList_outgoing_of_pulses w e completedSectors rfl hs.1 hb
      (pulse hs.1 hb) (shift.bounded hs.1 hb) hd hr
  intro d r hd hr L b hs htop
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 (op .final)
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hPrescription : LowerClockPrescription radial.low :=
    (rareReturn_registered_radial_lowerGain S rad F rfl plans.1 (op .final)).2.1
  obtain ⟨d₀, hd₀, hRadial, _⟩ :=
    closingList_registered_radial_homogeneous hCal.core hCal.generator radial hPrescription
  have hFix (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  have hEnergy (p : ℝ) (hp : 0 ≤ p) : PowerOrderOn x.F.energy x.energyMap univ p p :=
    (sharpTrueEnergy_registered F plans.1 (op .final) hCal hp (particle p hp)).1
  exact largeExit_of_clock_extract_prices w f completedSectors rfl reg.1.2.2 shift hEnergy
    (particle 1 zero_le_one).1 hFix hd₀ hRadial hd hr S.design.windows hs htop
    (large hd hr)

private theorem selected_pulse_laws (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {J : ℝ} {barrier : Barrier} {Y : Canonical.BH.System w f J barrier}
    {b : Radius} {calBody : Body.Calibration b} {M : Body.Assignment f calBody}
    (_bind : Binding M) {table : Canonical.BH.IdleLaw.Table Y}
    {place : Canonical.BH.IdleLaw.Placement M table} {chart : Canonical.BH.IdleLaw.Chart place}
    (_link : Canonical.BH.IdleLaw.Link place chart)
    (_carrier : (registeredLateSourceBlocks D F plans.1 (op .final) Y.clock).OnCarrier V)
    {A₀ A₁ : ℝ} (_ha : 1 ≤ A₀) (_hb : 1 ≤ A₁)
    (_forward : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₀ * (1+t)) (Q.map v))
    (_inverse : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₁ * (1+t)) (Q.map.symm v))
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    ∀ (_hPulse : PulseComparisons w e) (_hShift : PhysicalShift w),
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b) →
    FittedRegimePrices w e f completedSectors →
    Canonical.Radiation w e := by
  intro P F plans op f w e J barrier Y b calBody M bind table place chart link carrier A₀ A₁
    ha hb forward inverse reverse pulse shift rare large
  have hSharp := sharpReturns_of_selectedOpening S cal rad Z Q V A H m k ps G D bind link carrier
    ha hb forward inverse reverse
  have hOrders := (sharpTrueEnergy_paid_marked c ℓ hℓ).choose_spec.2 S hσ I cost hWindow
    cal rad Z Q V A H m k ps G D
  refine selected_pulse_laws_clock S cal rad Z Q V F.binding F.clockRotation
    F.occupied F.emission m k ps G D (fun p hp => (hOrders p hp).2.2) hSharp pulse shift rare ?_
  intro d r hd hr L b hs ht hRegime
  exact ⟨id, strictMono_id, large hd hr hs ht (hRegime.imp id And.left)⟩

/-- The actual small chart with one calibration, one energy stage payment and
the same classical return in all regimes. The remaining physical comparisons
are explicit at the field and background of the assembly. -/
theorem radiation_of_selected_estimates (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {J : ℝ} {barrier : Barrier} {Y : Canonical.BH.System w f J barrier}
    {b : Radius} {calBody : Body.Calibration b} {M : Body.Assignment f calBody}
    (_bind : Binding M) {table : Canonical.BH.IdleLaw.Table Y}
    {place : Canonical.BH.IdleLaw.Placement M table} {chart : Canonical.BH.IdleLaw.Chart place}
    (_link : Canonical.BH.IdleLaw.Link place chart)
    (_carrier : (registeredLateSourceBlocks D F plans.1 (op .final) Y.clock).OnCarrier V)
    {A₀ A₁ : ℝ} (_ha : 1 ≤ A₀) (_hb : 1 ≤ A₁)
    (_forward : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₀ * (1+t)) (Q.map v))
    (_inverse : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₁ * (1+t)) (Q.map.symm v))
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    ∀ (_hPulse : PulseComparisons w e) (_hShift : PhysicalShift w),
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
        (registeredFactors F plans.1 (op .final)) J₀},
    FieldPrincipalEnclosure clock →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    PulseClock w e (lateShear c) completedSectors whiteBasis →
    ∀ (_hLarge : ∀ {d}, closing c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
          FittedChargePrices w f completedSectors d L b y grad fit ∧
          RawMomentPrices w f completedSectors d L b y grad fit),
    Canonical.Radiation w e := by
  intro P F plans op f w e J barrier Y b calBody M bind table place chart link carrier A₀ A₁
    ha hb forward inverse reverse pulse shift paid late J₀ clock enclosure R hR square outer rate large
  exact selected_pulse_laws S cal rad Z Q V A H m k ps G D hσ I cost hWindow
    bind link carrier ha hb forward inverse reverse pulse shift
    (rare_of_selected_pulse_clock S cal rad Z Q V A H m k ps G D
      paid late enclosure hR square outer pulse shift.bounded rate) (FittedRegimePrices.of_raw (w := w) (f := f) (e := e) (S := completedSectors) rfl large)

end QG.Scalar.Dynamics.Radiation
