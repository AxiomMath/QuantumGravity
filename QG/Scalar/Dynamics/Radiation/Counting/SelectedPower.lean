import QG.Scalar.Dynamics.Radiation.Counting.SelectedCoefficient
import QG.Scalar.Dynamics.Radiation.SoftModes.PowerSelected
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs

/-! The registered radiation conclusion after the power-small comparison. -/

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
open private powerHistory_of_factors from QG.Scalar.Dynamics.Radiation.SoftModes.PowerSelected
open private selected_coefficient_comparisons from QG.Scalar.Dynamics.Radiation.Counting.SelectedCoefficient
open private selected_pulse_laws_clock from QG.Scalar.Dynamics.Radiation.Counting.SelectedEstimates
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

/-- After the power-small comparison the subpower fit can be supplied
on a further subsequence in each of the two clock regimes. -/
private theorem radiation_of_selected_clock_guard
    (particle : ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    LowSectorIdentities F →
    Canonical.SharpReturns w e → PhysicalShift w →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    (∀ v, finiteCount (base c) 2 v → V.map v = v) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      Q.map v = v) →
    PowerPlacementFix (base c) S.design.windows Q.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        subpower atTop L (fun n => |b n|⁻¹) 0 →
        (Tendsto (fun n => (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0) ∨
          (∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
            ε ≤ (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ)))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y grad fit,
          FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedChargePrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedMomentPrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit) →
    Canonical.Radiation w e := by
  intro P F plans op f w e low sharp shift paid late fix R hR square outer power broad
  let x := D.final F plans.1 (op .final)
  let p := RadialRegistration.atCut F plans.1 (op .final) S.core.fullSignedPackets
  let pack : Packets x := ⟨p.inject,p.same,p.others,p.measure,p.coarea⟩
  obtain ⟨pulse, rare⟩ := selected_coefficient_comparisons S cal rad Z Q V binding clock
    occupied emission m k ps G D particle low paid late fix hR square outer
    (fun _ hB => pulseCoefficientLimit pack rfl Z.scheduled hB e)
  refine selected_pulse_laws_clock S cal rad Z Q V binding clock occupied emission
    m k ps G D particle sharp pulse shift rare ?_
  intro d r hd hr L b hs ht hRegime
  rcases hRegime with ⟨a, ha, hb⟩ | ⟨hb, hClock⟩
  · obtain ⟨y, hY⟩ := powerHistory_of_factors S cal rad Z Q V binding clock occupied emission
      m k ps G D hR square power hd hr hs ht a ha hb
    exact ⟨id, strictMono_id, y, y, _, hY⟩
  · exact broad hd hr hs ht hb hClock

/-- Specialize the guard argument to an installed clock and link. -/
theorem radiation_of_selected_clock_low (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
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
    {B K : ℝ} (_bands : RegisteredSplitting.OuterBands c B K Q.map)
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    PhysicalShift w →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    (∀ v, finiteCount (base c) 2 v → V.map v = v) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      Q.map v = v) →
    PowerPlacementFix (base c) S.design.windows Q.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        subpower atTop L (fun n => |b n|⁻¹) 0 →
        (Tendsto (fun n => (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0) ∨
          (∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
            ε ≤ (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ)))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y grad fit,
          FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedChargePrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedMomentPrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit) →
    Canonical.Radiation w e := by
  intro P F plans op f w e J barrier Y b calBody M bind table place chart link carrier B K
    bands reverse
  have sharp := sharpReturns_of_selectedOpening S cal rad Z Q V A H m k ps G D bind link carrier
    (le_max_left 1 K) (le_max_left 1 K) bands.affine bands.inverse.affine reverse
  have hOrders := (sharpTrueEnergy_paid_marked c ℓ hℓ).choose_spec.2 S hσ I cost hWindow
    cal rad Z Q V A H m k ps G D
  exact radiation_of_selected_clock_guard S cal rad Z Q V F.binding F.clockRotation
    F.occupied F.emission m k ps G D (fun p hp => (hOrders p hp).2.2) (A.cover H P) sharp

/-- Obtain the low-sector placement test from the principal enclosure. -/
theorem radiation_of_selected_clock_power_extract (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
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
    {B K : ℝ} (_bands : RegisteredSplitting.OuterBands c B K Q.map)
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    PhysicalShift w →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
        (registeredFactors F plans.1 (op .final)) J₀},
    FieldPrincipalEnclosure clock →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      Q.map v = v) →
    PowerPlacementFix (base c) S.design.windows Q.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        subpower atTop L (fun n => |b n|⁻¹) 0 →
        (Tendsto (fun n => (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0) ∨
          (∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
            ε ≤ (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ)))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y grad fit,
          FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedChargePrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedMomentPrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit) →
    Canonical.Radiation w e := by
  intro P F plans op f w e J barrier Y b calBody M bind table place chart link carrier B K
    bands reverse shift paid late J₀ clock enclosure R hR square outer power broad
  exact radiation_of_selected_clock_low S cal rad Z Q V A H m k ps G D hσ I cost hWindow
    bind link carrier bands reverse shift paid late enclosure.low hR square outer power broad

/-- After the power-small comparison the subpower fit can be supplied
in each of the two clock regimes. -/
theorem radiation_of_selected_clock_power (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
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
    {B K : ℝ} (_bands : RegisteredSplitting.OuterBands c B K Q.map)
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    PhysicalShift w →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
        (registeredFactors F plans.1 (op .final)) J₀},
    FieldPrincipalEnclosure clock →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      Q.map v = v) →
    PowerPlacementFix (base c) S.design.windows Q.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        subpower atTop L (fun n => |b n|⁻¹) 0 →
        (Tendsto (fun n => (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0) ∨
          (∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
            ε ≤ (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ)))) →
        ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
          FittedChargePrices w f completedSectors d L b y grad fit ∧
          FittedMomentPrices w f completedSectors d L b y grad fit) →
    Canonical.Radiation w e := by
  intro P F plans op f w e J barrier Y b calBody M bind table place chart link carrier B K
    bands reverse shift paid late J₀ clock enclosure R hR square outer power broad
  refine radiation_of_selected_clock_power_extract S cal rad Z Q V A H m k ps G D hσ I cost hWindow
    bind link carrier bands reverse shift paid late enclosure hR square outer power ?_
  intro d r hd hr L b hs ht hb hClock
  exact ⟨id,strictMono_id,broad hd hr hs ht hb hClock⟩

/-- Every divergent subsequence with a fixed inverse-power bound uses the
physical signed word at the actual marked cut. The remaining divergent
comparison is restricted to inverse-subpower strengths. -/
theorem radiation_of_selected_power (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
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
    {B K : ℝ} (_bands : RegisteredSplitting.OuterBands c B K Q.map)
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    PhysicalShift w →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
        (registeredFactors F plans.1 (op .final)) J₀},
    FieldPrincipalEnclosure clock →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      Q.map v = v) →
    PowerPlacementFix (base c) S.design.windows Q.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        subpower atTop L (fun n => |b n|⁻¹) 0 →
        ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
          FittedChargePrices w f completedSectors d L b y grad fit ∧
          FittedMomentPrices w f completedSectors d L b y grad fit) →
    Canonical.Radiation w e := by
  intro P F plans op f w e J barrier Y b calBody M bind table place chart link carrier B K
    bands reverse shift paid late J₀ clock enclosure R hR square outer power broad
  refine radiation_of_selected_clock_power S cal rad Z Q V A H m k ps G D hσ I cost hWindow
    bind link carrier bands reverse shift paid late enclosure hR square outer power ?_
  intro d r hd hr L b hs ht hb _
  exact broad hd hr hs ht hb

end QG.Scalar.Dynamics.Radiation
