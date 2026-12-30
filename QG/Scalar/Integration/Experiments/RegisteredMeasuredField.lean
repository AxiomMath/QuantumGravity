import QG.Scalar.Fields.Newton.Cubic.NewtonKickSlab
import QG.Scalar.Fields.Newton.Cubic.NewtonSolvedRays
import QG.Scalar.Integration.Experiments.RegisteredCommonField
import QG.Scalar.Integration.ClockLines.RegisteredLineSeed
import QG.Scalar.Integration.Experiments.RegisteredMeasuredBank
import QG.Scalar.Integration.Calibration.RegisteredNativeLine
import QG.Scalar.Integration.ClockLines.RegisteredLineWords
import QG.Scalar.Integration.Shapes.RegisteredSignedBank
import QG.Scalar.Integration.Experiments.RegisteredLateAt
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientLow

/-! A common construction at the selected signed price. The cube
pays for both turns, the two delays are still free, and the marked
table is chosen before the original clock and polygon inputs.
The upper frame follows the physical columns. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open Filter Set MeasureTheory
open scoped NNReal Topology SchwartzMap
open RegisteredHead (Mixed fieldPrefix)
open QG.Scalar.Laboratory RegisteredPrincipalVacancies
open RegisteredClockBlocks (LineLaunch LineEnergy LineFraction LineCompression)
open ScalarModel ScalarModel.BH ScalarModel.Paths ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields Scattering
open Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation
open QG.Scalar.Measurements.Laboratory
open RegisteredEnergyOrigin (operating Probe Grants)
open RegisteredEmission (RawCopies openingRampAt)
open QG.Scalar.Geometry (CalibrationFit)
open Canonical.EmissionCovariance (Data)
open Canonical.MovingProduct (Cell)
open Canonical.BindingRanges (scale)
open QG.Scalar.Dynamics.Einstein (exists_orbit_reference exists_orbit_delayed_trial)
open private onMeasuredBank onMeasuredBank_intro from QG.Scalar.Integration.Experiments.RegisteredMeasuredBank
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The floor and all three operators for the later occupied read.
The guard base may still be raised after fixing the windows. -/
def LineFloor (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs} (clock : RegisteredClockStarts a A extra)
    (N : ℕ) : Prop :=
  QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
    ∃ (L : LineLaunch clock N) (U : LineEnergy L c) (Z : LineFraction U.E),
      ∀ b : ℝ, ∃ C : LineCompression U Z, b ≤ C.d.guard.base

theorem LineFloor.fraction {c : Constants} {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs} {clock : RegisteredClockStarts a A extra}
    {N : ℕ} (h : LineFloor c clock N) :
    Nonempty (RegisteredFractionInstallation a (clock.schedule N)) := by
  obtain ⟨_, L, _⟩ := h
  exact ⟨L.V⟩

/-- The radius ceiling is fixed with the shell scale. Some clock tests
ask for smaller size and time after seeing the physical trial. Give
those tests every kick slab below the ceiling. The fixed case uses
the same slab for all choices of the two delays. -/
private abbrev onKickSlab {c : Constants} {r₀ limit horizon a : ℝ}
    (afterTrial : Bool) (base : RegisteredSlab c r₀ limit horizon) (ha : 0 < a)
    (P : RegisteredSlab c r₀ limit horizon → Prop) : Prop :=
  match afterTrial with
  | false => P base
  | true => P base ∧ ∀ D₀ : RegisteredSlab c r₀ limit horizon, D₀.e.radius ≤ base.e.radius →
      P (newtonKickSlab D₀ ha)

private theorem kickSlab_eq {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {x y : ℝ} {hx : 0 < x} {hy : 0 < y}
    (eq : x = y) : newtonKickSlab D hx = newtonKickSlab D hy := by
  subst y
  rfl

private theorem onKickSlab_mono {c : Constants} {r₀ limit horizon a : ℝ}
    {afterTrial : Bool} {base : RegisteredSlab c r₀ limit horizon} {ha : 0 < a}
    {P Q : RegisteredSlab c r₀ limit horizon → Prop}
    (h : onKickSlab afterTrial base ha P) (f : ∀ D, P D → Q D) :
    onKickSlab afterTrial base ha Q := by
  cases afterTrial
  · exact f base h
  · exact ⟨f base h.1, fun D small => f _ (h.2 D small)⟩

private theorem onKickSlab_intro {c : Constants} {r₀ limit horizon a : ℝ}
    {afterTrial : Bool} {base : RegisteredSlab c r₀ limit horizon} {ha : 0 < a}
    {P : RegisteredSlab c r₀ limit horizon → Prop}
    (use : ∀ D₀ : RegisteredSlab c r₀ limit horizon, D₀.e.radius ≤ base.e.radius →
      P (newtonKickSlab D₀ ha)) : onKickSlab afterTrial (newtonKickSlab base ha) ha P := by
  cases afterTrial
  · exact use base le_rfl
  · exact ⟨use base le_rfl, use⟩

/-- Apply the solved signed equation and both marked soft readings
on one field. The cap precedes the cube, the signed price precedes
the windows and the two distance tests precede the laboratory.
Both clocks have the same chart and the same fixed head. -/
private theorem measured_field_with (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ)
    (afterTrial : Bool) (rateAt : ℝ → (ℕ → ℕ) → ℕ → ℝ)
    (project : ∀ {a b W power},
      WindowTests E (newtonWindowCost cost (rateAt a b)) W power →
      WindowTests E (newtonWindowCost cost (newtonSignedRate c C widths a b)) W power)
    (test : ∀ {n}, WickVertexCubeFamily n → ℕ → ℕ → ℝ → ℝ → Prop)
    (ready : ∀ {n} (cube : WickVertexCubeFamily n),
      ∀ᶠ visible in atTop, ∀ᶠ j₀ in atTop, ∀ a > 0, a ≤ aCap →
        ∃ ρ > 0, ∀ radius ≤ ρ, test cube visible j₀ a radius)
    (atFloor : ∀ {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
      {extra : StageSchedule A → ScheduleInputs}, RegisteredClockStarts a A extra → ℕ → Prop)
    (takeFloor : ∀ {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
      {extra : StageSchedule A → ScheduleInputs} {clock : RegisteredClockStarts a A extra} {N : ℕ},
      LineFloor c clock N → atFloor clock N)
    (retain : Prop → Prop → Prop)
    (keep : ∀ {test rest}, test → rest → retain test rest)
    (report : ∀ {x : Realized c}, Field x → Canonical.Background x → Prop → Prop → Prop)
    (use : ∀ {x : Realized c} (w : Field x) (B : Canonical.Background x) {shell late : Prop},
      shell → (∀ a q f V, calibrationData a q f V → NewtonCalibrationTerminalRMS w B a q f V) →
      MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G →
      late → report w B shell late) :
    ∃ Dbase : RegisteredSlab c r₀ limit horizon,
    ∃ (seed : 𝓢(ℝ, ℝ)) (norm : (∫ z : ℝ, (seed z)^2) = 1),
      Function.Even seed ∧ tsupport seed ⊆ Metric.ball 0 1 ∧
      (∀ j, packetWidth (QG.Scalar.Binding.PressureHardWindow.window seed (Real.sqrt (r j))) j) ∧
    ∃ (A : CollisionData) (ρ : ℝ) (collision : SmoothMixedCollision c A ρ),
      A.adjust = 0 ∧ A.Rs ≤ 1/2 ∧ (∀ j, A.R j < budget j) ∧
      max (A.R 5) A.Rs < cap ∧ ρ < T₀ ∧
    ∃ (b : ℕ → ℕ) (n j₀ visible : ℕ) (cube : WickVertexCubeFamily n)
      (motion : Bool → NewtonLocalGroup c) (shell : ℕ → Op completedHilbert),
      Tendsto b atTop atTop ∧ (∀ᶠ j in atTop, b j ≤ j) ∧
    onMeasuredBank afterTrial aCap c (adjusted A collision.adjustment)
      cube j₀ visible η δ b widths C fun S Z Y trial =>
      S.blocks.a ≤ aCap ∧ S.blocks.a ≤ 1 ∧
    onKickSlab afterTrial Dbase S.fit.region.a_pos fun D =>
      retain (test cube visible j₀ S.blocks.a D.e.radius ∧
        (∃ D₀ : RegisteredSlab c r₀ limit horizon, D = newtonKickSlab D₀ S.fit.region.a_pos) ∧
        TrialOnsets S.design.windows ∧ S.design.windows.stage (2^S.blocks.trialPower) < j₀ ∧
        NewtonLocalRotation Z motion)
        (WindowTests E (newtonWindowCost cost (rateAt S.blocks.a b))
          S.design.windows S.blocks.trialPower) ∧
      FittedFieldAction S.fit ∧
    ∀ {τ σ : ℝ}, τ ∈ Ioc 0 (1/2048) → 0 ≤ σ →
    ∀ (start accuracy size : ℕ → ℕ)
      (tests : ℕ → Cell → Finset (Op (elementaryInputs c).witness.H)),
      (∀ k : ℕ, 0 < k → ∀ᶠ m : ℕ in atTop, ∀ i : QG.Scalar.Binding.MovingFillingFamilies.RowCell m,
        QG.Scalar.Binding.PrivateModeSelection.Tests (tests k i.val) ((scale m)^(size k))) →
    ∃ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ))
      (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ),
    (∀ m, ∀ hm : sched.first ≤ m, start (sched.stage m) ≤ m ∧
      QG.Scalar.Binding.PrivateModeSelection.Uniform (sched.family m hm) (fun i => tests (sched.stage m) i.val)
        (1 / (scale m)^(accuracy (sched.stage m)))) ∧
    let J₀ := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ {t b₀ : ℝ}, t ∈ Ioc (0:ℝ) 1 → b₀ ∈ Ioc (0:ℝ) (1/20) →
    ∀ (C₀ : ℝ) {width : ℕ → ℝ}, subpower atTop r width 0 →
    ∃ (M₀ : ℝ) (start₀ : ℕ) (e : ℝ), 0 < e ∧
    ∀ (pair : Canonical.BH.Pair J₀) (inputs : ScheduleInputs)
      (extra : StageSchedule inputs → ScheduleInputs) (menu : ℕ → Finset Wave) (prompt : ℕ),
    ∃ clock : RegisteredClockStarts pair inputs
      (fun t => ((extra t).afterWindows S.design.windows S.blocks.trialPower).withPrompt menu),
    ∀ᶠ N : ℕ in atTop, prompt ≤ N ∧ atFloor clock N ∧
    ∃ (K Khead : ℝ) (_hK : 17 ≤ K) (_hm : 1 ≤ Khead) (T : QG.Scalar.Binding.PrivateBinding.Table sched N)
      (_prices : TableBounds T K Khead),
    ∀ᶠ first : ℕ in atTop, N ≤ first ∧
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (tol : ℕ → ℝ), (∀ j, 0 < tol j) →
    ∃ space species : ℕ → ℝ, (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ d d' : ℕ → ℝ, space ≤ d → species ≤ d' →
    (∀ j, Captures c (nearBand_measurable c j) (nearTest c S.design.g d j)
        (modes j) (dim j) (r j) (tol j) ∧
      Captures c (speciesBand_measurable c j) (speciesTest c S.design.g d' j)
        (modes j) (dim j) (r j) (tol j)) ∧
    ∃ word : PhysicalWord S Y motion (clock.schedule N) first d d' shell,
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let s := clock.schedule N
    Ultrasoft Q ∧ (∀ i ≤ first, word.Windows (clock.schedule i)) ∧
    ∀ (V₀ : FactorMap (elementaryBoundary c)) (Zb : RegisteredClockBlocks), Zb.s = s →
    ∀ (g₀ : Guard.Cut (base c) Zb.s J₀) (aux : Set completedHilbert.E),
      Zb.OriginalPlacement V₀ g₀ aux M₀ C₀ t b₀ width start₀ →
    ∃ (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j),
    let V := V₀.trans (lab.factor bins)
    retain (Zb.LaboratoryPlacement V₀ lab bins (Real.sqrt (J₀/2))) <|
    ∀ (law : Measure Front.Fine) [IsFiniteMeasure law]
      (hrev : MeasurePreserving Front.reverse law law)
      (hpos : ∀ j, 0 < law {q | q.1.1 = j}) (nlist : ℕ → ℕ → ℕ)
      (entries : ∀ j k, Fin (nlist j k) → Lp completedHilbert.E 2 (law.prod (volume : Measure ℝ)))
      (P : RegisteredClockBlocks.LineFlights (base c) Zb.s)
      (sources : ∀ j, Zb.s.floor ≤ j → Zb.LineSource P law j),
      let data := fun j hj => (sources j hj).data seed norm QG.Scalar.Binding.radius.b
      let reverse := fun j hj => (sources j hj).reverse
      let line := Zb.stoppedLine T law hrev hpos entries data reverse
      (∀ a v, line a (Zb.markedInterval a v) = line a v) ∧
    ∃ O : RegisteredReserveInputs (.marked T),
      O.Q = Zb.Q V₀.map ∧ O.analyse = Zb.markedRead V T line ∧
      (∀ a : Cell, Zb.s.floor ≤ a.dyad → O.analyse a = Zb.markedRead V₀ T line a) ∧
    ∀ (IZ : Iso completedHilbert completedHilbert)
      (B : RawCopies (base c) IZ (max 22 sched.C) N)
      (σ₀ : ℕ → Spectral completedHilbert QG.Scalar.Microscopic.PhysicalClockFactor.Label),
      Function.Injective B.s →
      (∀ key, let v := B.s key
        v.2.2 ≤ 1/16 ∧ (∃ n : ℤ, v.2.1 = n * weight s v.1) ∧ ∃ m : ℕ, v.2.2 = m * s.ζ v.1) →
      (∀ j U, MeasurableSet U → Data (x := base c) ((σ₀ j).P U)) →
      (∀ j U, MeasurableSet U → Commute (Zb.half V₀.map true j) ((σ₀ j).P U)) →
      (∀ j v, ∀ᵐ y ∂(σ₀ j).law v, y.1.1 = j) →
    ∀ slices : B.PositiveSlices σ₀ (Zb.half V₀.map true),
    ∃ (M : Marked.Opening O) (H : M.Bounds),
      M.angle = openingRampAt B.s ∧ M.resolution = σ₀ ∧
      (∀ j v, Zb.half V₀.map true j v = v →
        HasSum (fun q => slices.output j q v) (M.read.column j v)) ∧
      (∀ d j v, v ∈ B.slots d j → M.bank.source.shift v = IZ v) ∧
    retain (M.generators.generators = B.waves)
    (∀ (bud : ℕ → ℝ≥0) (families : ℕ → Set (Unitary completedHilbert completedHilbert))
      (pieces stockSize length : ℕ → ℕ), (∀ i, PrecompactUnitaryFamily (families i)) →
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
    let F := M.family H (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V)
    (∀ v, let a := T.fixed.fixed v
      F.occupied.map a = a ∧ F.clockRotation.map a = a ∧ F.emission.map a = a) ∧
    FrameTests S bud (fun i => fieldUnits F ∪ families i) pieces stockSize length σ
      (einsteinTable c ℓ hℓ) U massFloor ∧ U.fit.flat = trial.trial.joint ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let q := (registeredPlans F m k).2
      let o := operating S F ps G
      let w := D.field F p (o .final)
      let x := D.final F p (o .final)
      let X := finalCut F p (o .final)
      let f := registeredFactors F p (o .final)
      waveConclusion S F p q ps G ∧
      x.Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
      RegisteredProductOrders F ∧ RegisteredCutOrders (D.stopped F q (o .stopped)) ∧
      (∀ l ≥ (1 : ℝ), ∀ v z : completedHilbert.E,
        Graph ((base c).F.energy.power (23/15)) v z →
        let u : completedHilbert.E := completedSectors.scaling l v
        let a : completedHilbert.E := F.binding.map.symm ((fieldPrefix F).symm u)
        let fixed : completedHilbert.E := T.fixed.fixed a
        let rest : completedHilbert.E :=
          F.emission.map.symm (F.occupied.map.symm (F.clockRotation.map (a - fixed)))
        x.J.symm u = fixed + rest ∧ Mixed c fixed (4*Khead*(4/c.mass)^(23/15 : ℝ)*‖z‖)) ∧
      ∃ h : lab.Installed (QG.Scalar.Measurements.Laboratory.registered D F p (o .final)),
      h.placement.experiment.delivered ∧ RegisteredCutOrders x ∧
      NewtonAt D collision S trial Y s d F p (o .final) ∧
      (∀ l : Layout, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ B : Reset l a c, Canonical.Gate.GateLimit w B) ∧
      report w (D.background F p (o .final)) (NewtonGradientShell S.design trial.stages)
        (LateAt collision S F p ps G) ∧
      (∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
        ∀ v, boundedEnergy X e v → U v = v) ∧
      RadialRegistration.FieldTail Q V F.binding F.clockRotation F.occupied F.emission ∧
      DatedAt collision S F p q ps G ∧ SoftAt collision S F p ps G) := by
  obtain ⟨seed, even, support, norm, widths₀⟩ := RegisteredClockBlocks.exists_line_seed
  obtain ⟨a₁, ha₁, solve⟩ := newton_solved_rays c
  obtain ⟨a₂, ha₂, gradient⟩ := newton_gradient_shell c
  obtain ⟨price, paid, A, ρ, collision, hAdj, hs, sizes, reserve, hρ, frozen, prices₀,
    b, n, j₀, visible, cube, motion, S₀, Z₀, Y₀, original, lower,
    ⟨atClock, finish, arcsAt, accepted⟩, tends, slow₀, small₀, unit₀, mass₀, high₀, _,
    layer₀, high, onsets₀, after₀, fit₀, rates₀, wick₀, rotation₀, calibrate₀, ⟨α, _, match₀⟩,
    count₀, action₀, low₀⟩ :=
    exists_orbit_reference c T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
      (min aCap (min a₁ a₂)) massFloor (lt_min ha (lt_min ha₁ ha₂)) hm
      tariff E widths cost rateAt hL ℓ hℓ hε hη hδ fast layer highFloor floor _
      (fun cube => ((exists_lineWords c cube).choose_spec.2.and ((solve cube).and
        ((newton_global_arcs c cube).and (ready cube)))).mono fun _ h =>
          (Eventually.of_forall fun _ => h.1).and (h.2.1.and (h.2.2.1.and h.2.2.2)))
  let shell := (exists_lineWords c cube).choose
  let ref : MeasuredReference c (adjusted A collision.adjustment) cube j₀ visible η δ b widths C :=
    ⟨S₀, Z₀, Y₀, original, lower, action₀, low₀⟩
  obtain ⟨ownCap, appliedCap⟩ := le_min_iff.mp small₀
  obtain ⟨r₁, hr₁, testRadius⟩ := accepted S₀.blocks.a S₀.blocks.a_pos ownCap
  obtain ⟨smallSlab⟩ := exists_registeredSlab c (lt_min hr₀ hr₁) hlimit hhorizon
  let D₀ : RegisteredSlab c r₀ limit horizon :=
    { smallSlab with radius_le := smallSlab.radius_le.trans (min_le_left _ _) }
  let D := newtonKickSlab D₀ S₀.blocks.a_pos
  refine ⟨D, seed, norm, even, support, widths₀, A, ρ, collision, hAdj, hs, sizes, reserve,
    hρ, b, n, j₀, visible, cube, motion, shell, tends, slow₀, onMeasuredBank_intro ref ownCap ?_⟩
  intro delay R hd hR
  obtain ⟨S, trial, mesh, hw, delayEq, scaleEq, power, carrier, hLow, flat, map, _, _, act,
    stages, agree, angular⟩ :=
    exists_orbit_delayed_trial S₀ original lower low₀ high₀ match₀ count₀ action₀ delay R hd hR
  obtain ⟨Z, Y, sameZ, sameY, rotation⟩ :
      ∃ (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
        (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
        HEq Z Z₀ ∧ HEq Y Y₀ ∧ NewtonLocalRotation Z motion := by
    rw [carrier, hw, agree.scale]
    exact ⟨Z₀, Y₀, HEq.rfl, HEq.rfl, rotation₀⟩
  have onsets : TrialOnsets S.design.windows := hw.symm ▸ onsets₀
  have after : S.design.windows.stage (2^S.blocks.trialPower) < j₀ := by
    rw [hw, power]
    exact after₀
  have fitTests : WindowTests E (einsteinEnergyStageCost c price cost)
      S.design.windows S.blocks.trialPower := by rw [hw, power]; exact fit₀
  have rates : WindowTests E (newtonWindowCost cost (rateAt S.blocks.a b))
      S.design.windows S.blocks.trialPower := by rw [hw, power, agree.scale]; exact rates₀
  have wick : WindowTests E (newtonWickCost c S.blocks.a (fun j => b j) widths)
      S.design.windows S.blocks.trialPower := by rw [hw, power, agree.scale]; exact wick₀
  have calibrate : ∀ σ, Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ)) := by
    rw [carrier, hw, power]
    exact calibrate₀
  have hB : S.mesh.B < massFloor := by rw [mesh]; exact mass₀
  have hh : S.mesh.B < S.design.windows.high := by rw [hw, mesh]; exact high₀
  have layerStart : (2:ℝ)^(layer+1) ≤ S.design.windows.high := by rw [hw]; exact layer₀
  have arcs := arcsAt Y hδ.1 S.blocks.a_pos S.design.g
  obtain ⟨raysCap, lowCap⟩ := le_min_iff.mp (agree.scale.trans_le appliedCap)
  refine ⟨S, Z, Y, trial, delayEq, scaleEq,
    ⟨mesh, hw, hLow, flat, map, stages, sameZ, sameY, agree, angular⟩,
    agree.scale.trans_le ownCap, agree.scale.trans_le unit₀, ?_⟩
  rw [show D = newtonKickSlab D₀ S.blocks.a_pos from kickSlab_eq D₀ agree.scale.symm]
  refine onKickSlab_intro ?_
  intro initial hRadius
  let D := newtonKickSlab initial S.fit.region.a_pos
  have tests : test cube visible j₀ S.blocks.a D.e.radius := by
    rw [agree.scale]
    exact testRadius D.e.radius (hRadius.trans (smallSlab.radius_le.trans (min_le_right _ _)))
  have low : NewtonGradientShell S.design trial.stages :=
    gradient S.design trial.stages trial.bounds trial.controls lowCap tends trial.width
  have rays := finish D collision S trial Y hδ.1 raysCap slow₀ (project rates) rotation
  refine ⟨keep ⟨tests, ⟨initial, rfl⟩, onsets, after, rotation⟩ rates, act, ?_⟩
  intro τ σ hτ hσ start accuracy size tests hTests
  obtain ⟨cal⟩ := calibrate σ
  obtain ⟨sched, uniform⟩ := QG.Scalar.Binding.PrivateModeSelection.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration hτ.1 hτ.2 start accuracy size tests hTests
  have high' : ∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
      (Real.log e)^3 / e ≤ 1 := by rw [carrier]; exact high
  obtain ⟨K, hK, Khead, hKhead, starts⟩ := atClock D collision S trial Y hAdj act hη.le
    rotation onsets high' fitTests rates wick hτ sched
  refine ⟨cal, sched, uniform, ?_⟩
  intro J₀ t b₀ ht hb₀ C₀ width hw
  obtain ⟨M₀, start₀, common⟩ :=
    eventually_common D collision S trial Y sched paid fitTests hσ cal hAdj act hη.le
      hB hh hl layerStart frozen ht hb₀ C₀ hw
  obtain ⟨e, he, squares⟩ := D.eventually_blockSquare
    (half_pos (half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))))
  refine ⟨M₀, start₀, e, he, ?_⟩
  intro pair inputs extra menu prompt
  obtain ⟨clock, floors⟩ := starts pair inputs extra menu prompt
  refine ⟨clock, ?_⟩
  filter_upwards [floors, common, squares, RegisteredClockBlocks.eventually_native c]
    with N floorData applied sq native
  obtain ⟨hp, live, _, ready, L, U₀, Zf, guard, T, prices, words⟩ := floorData
  refine ⟨hp, takeFloor ⟨live, L, U₀, Zf, guard⟩, K, Khead, hK, hKhead, T, prices, ?_⟩
  filter_upwards [words.with_profiles rates (arcs (clock.schedule N)), rays (clock.schedule N)]
    with first pick atWord
  obtain ⟨hfirst, _, _, _, chooseWord⟩ := pick
  refine ⟨hfirst, ?_⟩
  intro modes compact dim tol htol
  obtain ⟨d₀, d₁, range, pos⟩ := chooseWord modes compact dim tol htol
  refine ⟨d₀, d₁, range, ?_⟩
  intro d d' hd₀ hd₁
  obtain ⟨captures, word, soft, windows, arcs₀, _⟩ := pos d d' hd₀ hd₁
  refine ⟨fun j => ⟨(captures j).1, (captures j).2.1⟩, word, ?_⟩
  intro Q s
  refine ⟨soft, windows, ?_⟩
  intro V₀ Zb hz g₀ aux old
  have mesh := (clock.timing N).2.2.2.2.2.2.1
  obtain ⟨P₁, P₂, lab, bins, place, install⟩ :=
    applied ready hK hKhead prices (clock.timing N).1 mesh word V₀ Zb hz g₀ aux old
  refine ⟨P₁, P₂, lab, bins, ?_⟩
  intro V
  refine keep place ?_
  intro law finite hrev hpos nlist entries P sources data reverse line
  have late : N ≤ Zb.s.floor := by rw [hz, (clock.timing N).1]
  obtain ⟨trim, budget₀, cov, actions⟩ :=
    native T Zb late law hrev hpos entries P sources seed norm (fun _ => QG.Scalar.Binding.radius.b)
  obtain ⟨O, head, analysis, active, opening⟩ := install line budget₀ cov actions
  refine ⟨trim, O, head, analysis, active, ?_⟩
  intro IZ B σ₀ one grid events cuts labels slices
  have grid' : ∀ key, let v := B.s key
      v.2.2 ≤ 1/16 ∧ (∃ n : ℤ, v.2.1 = n * weight Zb.s v.1) ∧
        ∃ m : ℕ, v.2.2 = m * Zb.s.ζ v.1 := by rw [hz]; exact grid
  obtain ⟨M, copies, generated, H, angle, spectrum, pos, _, shift, one', grid₀, frames, poles⟩ :=
    B.signed_bank_with_generators Zb V₀ O σ₀ hK prices.depths head reverse one grid' events cuts labels slices
  refine ⟨M, H, angle, spectrum, pos, shift, keep generated ?_⟩
  intro bud families pieces stockSize length hExtra
  obtain ⟨U, hU, signed, flat, registrations⟩ :=
    opening M copies H.admitted H.cosine H.sine bud families pieces stockSize length hExtra
  refine ⟨U, hU, ?_⟩
  intro F
  refine ⟨M.fixed H (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V), signed, flat, ?_⟩
  intro m k ps G p q o w x X f
  obtain ⟨waves, same, product, stopped, h, split, nw, dated⟩ := registrations m k ps G
  obtain ⟨gate, seven⟩ := atWord word arcs₀ (S.bounds U hU) hU F rfl rfl p (o .final) h.orders nw
  obtain ⟨terminal, measurements₇⟩ := seven low
  rw [hz] at grid₀
  obtain ⟨tail, measurements⟩ := dated one' grid₀ frames poles
  have fixes := (sq M H (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V) p (o .final)
    Zb late place.carrier (head.trans place.head.symm) copies place.square Q
      (fun v hv => (word.bands.low v hv).1)).2
  exact ⟨waves, same, product, stopped, split, h, h.delivery, h.orders, nw, gate,
    use w (D.background F p (o .final)) (shell := NewtonGradientShell S.design trial.stages)
      low terminal measurements₇
      (late_of_tail collision S hAdj prices₀ cal hU act Z Q V M H m k ps G tail e he fixes),
    fixes, tail, measurements, DatedAt.soft collision S F p q ps G (S.bounds U hU) hU rfl
      Z Q rfl measurements he fixes⟩

/-- The seven terminal RMS readings, measured coupling, tensor sign and
entanglement on the common field and its own sourced background. -/
abbrev measured_field_rays (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ) :=
  measured_field_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (newtonSignedRate c C widths) (fun h => h) (fun _ _ _ _ _ => True)
    (fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨r₀, hr₀, fun _ _ => trivial⟩)
    (fun {_} {a} {_} {_} clock N => Nonempty (RegisteredFractionInstallation a (clock.schedule N)))
    (fun h => h.fraction)
    (fun _ rest => rest) (fun _ rest => rest)
    (fun w B _ _ =>
      (∀ a q f V, calibrationData a q f V → NewtonCalibrationTerminalRMS w B a q f V) ∧
      MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G)
    (by
      intro x w B shell late low terminal experiments _
      exact ⟨terminal, experiments⟩)

/-- The original application with an explicit low-frequency test. -/
abbrev measured_field (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ) :=
  measured_field_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (newtonSignedRate c C widths) (fun h => h) (fun _ _ _ _ _ => True)
    (fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨r₀, hr₀, fun _ _ => trivial⟩)
    (fun {_} {a} {_} {_} clock N => Nonempty (RegisteredFractionInstallation a (clock.schedule N)))
    (fun h => h.fraction)
    (fun _ rest => rest) (fun _ rest => rest)
    (fun w _ shell _ =>
      shell → MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G)
    (by
      intro x w B shell late low terminal experiments _ _
      exact experiments)

/-- Retain the physical compression through both soft experiments,
all seven Newton readings and both cut orders on the same field. -/
abbrev measured_field_compression (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ) :=
  measured_field_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (newtonSignedRate c C widths) (fun h => h) (fun _ _ _ _ _ => True)
    (fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨r₀, hr₀, fun _ _ => trivial⟩)
    (LineFloor c) (fun h => h)
    (fun _ rest => rest) (fun _ rest => rest)
    (fun w B _ _ =>
      (∀ a q f V, calibrationData a q f V → NewtonCalibrationTerminalRMS w B a q f V) ∧
      MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G)
    (by
      intro x w B shell late low terminal experiments _
      exact ⟨terminal, experiments⟩)

/-- The stationary and unmarked dated estimates at every degree,
on the cut with the seven normalized Newton readings. The change
of marks in LateAt uses this collision, partition, radius and field. -/
abbrev measured_field_late (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ) :=
  measured_field_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (newtonSignedRate c C widths) (fun h => h) (fun _ _ _ _ _ => True)
    (fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨r₀, hr₀, fun _ _ => trivial⟩)
    (LineFloor c) (fun h => h)
    (fun _ rest => rest) (fun _ rest => rest)
    (fun w B _ late =>
      (∀ a q f V, calibrationData a q f V → NewtonCalibrationTerminalRMS w B a q f V) ∧
      (MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G) ∧ late)
    (by
      intro x w B shell late low terminal experiments dated
      exact ⟨terminal, experiments, dated⟩)

end QG.Scalar.Integration.Marked
