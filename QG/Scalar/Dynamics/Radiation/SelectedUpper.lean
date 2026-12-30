import QG.Scalar.Dynamics.Radiation.Counting.SelectedEnclosed
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedFlat

/-! The physical word on histories with a positive lower bound for the scaled incident
square. -/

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
open RegisteredEnergyOrigin (Probe Grants operating)
open private broad_flat_of_factors from QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedFlat
open private radiation_of_selected_clock_guard from QG.Scalar.Dynamics.Radiation.Counting.SelectedPower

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
    (V : FactorMap (elementaryBoundary c))
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)


open RegisteredSplitting (outerWord)
open RegisteredNearby (NewtonRows PhysicalWord)

variable {δ : ℝ} {visible : ℕ}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D₀ D₁ : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D₀ D₁ shell)


set_option quotPrecheck false in
local notation "E₀" => (elementaryBoundary c).boundary.fock.energy

set_option backward.isDefEq.respectTransparency false in
/-- The clock split keeps the same classical return and the actual
expectation centre on every further subsequence. -/
private theorem radiation_of_factor_paths (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hδ : 0 < δ)
    (particle : ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) :
    let U := outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R
    let P := calibratedPrincipal S cal rad (Z.regular U) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    LowSectorIdentities F → Canonical.SharpReturns w e → PhysicalShift w →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    (∀ v, finiteCount (base c) 2 v → V.map v = v) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      U.map v = v) →
    PowerPlacementFix (base c) S.design.windows U.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r → ∀ {L b}, SmallSignal L b →
      Tendsto (countScale L b) atTop atTop → subpower atTop L (fun n => |b n|⁻¹) 0 →
      (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
        ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          BroadFittedPath e f completedSectors (lateShear c) d (L ∘ φ) (b ∘ φ)) →
    Canonical.Radiation w e := by
  intro U P F plans op f w e low sharp shift paid late fix R hR square outer power broad
  refine radiation_of_selected_clock_guard S cal rad Z U V binding clock occupied emission
    m k ps G D particle low sharp shift paid late fix hR square outer power ?_
  intro d r hd hr L b hs ht hb hClock
  let x := D.final F plans.1 (op .final)
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hPart (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plans.1 (op .final)
    (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) (op .final) plans.1.registeredApproximation
  have hPath : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      BroadFittedPath e f completedSectors (lateShear c) d (L ∘ φ) (b ∘ φ) := by
    rcases hClock with hSmall | hLarge
    · have hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold
          (S.design.windows.stage l) ≤ l := eventually_atTop.2 ⟨_,paid⟩
      exact ⟨id,strictMono_id,broad_flat_of_factors S cal rad Z V binding clock occupied emission
        m k ps G D Q hF hPay hδ power hs hSmall hd hr⟩
    · exact broad hd hr hs ht hb hLarge
  obtain ⟨φ,hφ,hPath⟩ := hPath
  have hTop := hφ.tendsto_atTop
  have hs' : SmallSignal (L ∘ φ) (b ∘ φ) := ⟨hs.1.comp hTop,hs.2.comp hTop⟩
  exact ⟨φ,hφ,BroadFittedPath.prices (x := x) (e := e) w (lateShear c) completedSectors
    whiteBasis rfl hAssigned hBounds hR square hPart hd hr hs' (ht.comp hTop)
    (fun ε hε => hTop.eventually (hb ε hε)) hPath⟩

set_option backward.isDefEq.respectTransparency false in
/-- The marked table supplies the four late factors and their low identities. -/
private theorem radiation_of_selected_upper_guard (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let U := outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R
    let P := calibratedPrincipal S cal rad (Z.regular U) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    Canonical.SharpReturns w e →
    (∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular U).map else (Z.regular U).map.symm)) →
    PrincipalImpulses c P.field.map (lateShear c) whiteBasis →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    (∀ v, finiteCount (base c) 2 v → V.map v = v) →
    ∀ rows : ShiftRows c, rows.Enclosed → rows.MarkedWindows A V.map →
    (∀ v, Canonical.BodyPlacement.Supported (base c) v (fun n u σ => ¬ rows.low n u σ) →
      V.map v = v) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      U.map v = v) →
    PowerPlacementFix (base c) S.design.windows U.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r → ∀ {L b}, SmallSignal L b →
      Tendsto (countScale L b) atTop atTop → subpower atTop L (fun n => |b n|⁻¹) 0 →
      (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
        ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          BroadFittedPath e f completedSectors (lateShear c) d (L ∘ φ) (b ∘ φ)) →
    Canonical.Radiation w e := by
  intro U P F plans op f w e sharp hSigned impulse paid late fix rows hr levels off R hR square
  have shift : PhysicalShift w :=
    physicalShift_of_marked S cal rad Z U V A H m k ps G D hσ I cost hWindow
      Q.bands hSigned impulse rows hr levels off
  have hOrders := (sharpTrueEnergy_paid_marked c ℓ hℓ).choose_spec.2 S hσ I cost hWindow
    cal rad Z U V A H m k ps G D
  exact radiation_of_factor_paths S cal rad Z V F.binding F.clockRotation F.occupied F.emission
    m k ps G D Q hF hδ (fun p hp => (hOrders p hp).2.2) (A.cover H P) sharp shift paid late fix hR square

set_option backward.isDefEq.respectTransparency false in
/-- Use the installed clock to obtain the sharp returns on this word. -/
theorem radiation_of_selected_upper_low (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let U := outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R
    let P := calibratedPrincipal S cal rad (Z.regular U) V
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
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    (∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular U).map else (Z.regular U).map.symm)) →
    PrincipalImpulses c P.field.map (lateShear c) whiteBasis →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    (∀ v, finiteCount (base c) 2 v → V.map v = v) →
    ∀ rows : ShiftRows c, rows.Enclosed → rows.MarkedWindows A V.map →
    (∀ v, Canonical.BodyPlacement.Supported (base c) v (fun n u σ => ¬ rows.low n u σ) →
      V.map v = v) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      U.map v = v) →
    PowerPlacementFix (base c) S.design.windows U.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r → ∀ {L b}, SmallSignal L b →
      Tendsto (countScale L b) atTop atTop → subpower atTop L (fun n => |b n|⁻¹) 0 →
      (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
        ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          BroadFittedPath e f completedSectors (lateShear c) d (L ∘ φ) (b ∘ φ)) →
    Canonical.Radiation w e := by
  intro U P F plans op f w e J barrier Y b calBody M bind table place chart link carrier reverse
  have sharp := sharpReturns_of_selectedOpening S cal rad Z U V A H m k ps G D bind link carrier
    (le_max_left 1 _) (le_max_left 1 _) Q.bands.affine Q.bands.inverse.affine reverse
  exact radiation_of_selected_upper_guard S cal rad Z V A H m k ps G D Q hF hδ hσ I cost hWindow
    sharp

set_option backward.isDefEq.respectTransparency false in
/-- The enclosure supplies both the low count and the off-support identities. -/
theorem radiation_of_selected_upper_extract (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let U := outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R
    let P := calibratedPrincipal S cal rad (Z.regular U) V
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
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    (∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular U).map else (Z.regular U).map.symm)) →
    PrincipalImpulses c P.field.map (lateShear c) whiteBasis →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
        (registeredFactors F plans.1 (op .final)) J₀}
      (E : FieldPrincipalEnclosure clock) (rows : ShiftRows c),
    rows.Enclosed → rows.MarkedWindows A V.map →
    (∀ v ∈ E.generators, Canonical.BodyPlacement.Supported (base c) v rows.low) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      U.map v = v) →
    PowerPlacementFix (base c) S.design.windows U.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r → ∀ {L b}, SmallSignal L b →
      Tendsto (countScale L b) atTop atTop → subpower atTop L (fun n => |b n|⁻¹) 0 →
      (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
        ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          BroadFittedPath e f completedSectors (lateShear c) d (L ∘ φ) (b ∘ φ)) →
    Canonical.Radiation w e := by
  intro U P F plans op f w e J barrier Y b calBody M bind table place chart link carrier
    reverse hSigned impulse paid late J₀ clock E rows hr levels generators R hR square
    outer power broad
  exact radiation_of_selected_upper_low S cal rad Z V A H m k ps G D Q hF hδ
    hσ I cost hWindow bind link carrier reverse hSigned impulse paid late E.low rows hr levels
    (hr.fix E generators) hR square outer power broad

set_option backward.isDefEq.respectTransparency false in
/-- Specialization to a supplied trajectory along the full sequence. -/
theorem radiation_of_selected_upper (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let U := outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R
    let P := calibratedPrincipal S cal rad (Z.regular U) V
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
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    (∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular U).map else (Z.regular U).map.symm)) →
    PrincipalImpulses c P.field.map (lateShear c) whiteBasis →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
        (registeredFactors F plans.1 (op .final)) J₀}
      (E : FieldPrincipalEnclosure clock) (rows : ShiftRows c),
    rows.Enclosed → rows.MarkedWindows A V.map →
    (∀ v ∈ E.generators, Canonical.BodyPlacement.Supported (base c) v rows.low) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      U.map v = v) →
    PowerPlacementFix (base c) S.design.windows U.map →
    (∀ {d r}, closing c d → Canonical.ReturnWave e d r → ∀ {L b}, SmallSignal L b →
      Tendsto (countScale L b) atTop atTop → subpower atTop L (fun n => |b n|⁻¹) 0 →
      (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
        ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) →
        BroadFittedPath e f completedSectors (lateShear c) d L b) →
    Canonical.Radiation w e := by
  intro U P F plans op f w e J barrier Y b calBody M bind table place chart link carrier
    reverse hSigned impulse paid late J₀ clock E rows hr levels generators R hR square
    outer power broad
  refine radiation_of_selected_upper_extract S cal rad Z V A H m k ps G D Q hF hδ hσ I cost
    hWindow bind link carrier reverse hSigned impulse paid late E rows hr levels generators
    hR square outer power ?_
  intro d r hd hr L b hs ht hb hClock
  exact ⟨id,strictMono_id,broad hd hr hs ht hb hClock⟩

end QG.Scalar.Dynamics.Radiation
