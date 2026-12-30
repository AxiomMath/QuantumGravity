import QG.Scalar.Integration.Experiments.RegisteredMeasuredLine
import QG.Scalar.Integration.Emission.RegisteredFlightBank

/-! Install the preselected mounted bank on the measured line.
The actual clocks, shifts and every original column now come from
the same stopped flights as the two spatial summands. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open Filter Set MeasureTheory
open scoped NNReal Topology SchwartzMap InnerProductSpace
open RegisteredHead (Mixed fieldPrefix)
open QG.Scalar.Laboratory RegisteredPrincipalVacancies
open ScalarModel ScalarModel.BH ScalarModel.Paths ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields Scattering
open Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation
open QG.Scalar.Measurements.Laboratory
open RegisteredEnergyOrigin (operating Probe Grants)
open RegisteredEmission (RawCopies openingRampAt)
open QG.Scalar.Geometry (CalibrationFit)
open Canonical.MovingProduct (Cell)
open Canonical.BindingRanges (scale)
open RegisteredClockBlocks
open Canonical.BH (bandProject)
open RegisteredEmission (MountedBank OriginalStage exists_mounted_flight_bank_late)
open RegisteredEmission.ShapeGrid (OpeningRead)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign)
open Canonical.BH (sourceEnd)
open Canonical.BH.Page (pageDate)
open private onMeasuredBank onMeasuredBank_mono from QG.Scalar.Integration.Experiments.RegisteredMeasuredBank
open private onKickSlab onKickSlab_mono from QG.Scalar.Integration.Experiments.RegisteredMeasuredField
open private measured_field_line_with from QG.Scalar.Integration.Experiments.RegisteredMeasuredLine

universe u

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- Select the signed refinement and hard shells before the common
clock floor. Both signed tests and the early deadline hold on one
contact per key. The ordered read completes the marked bank,
including the whole tower of shifts. Both registered plans and the
three experiments use that installation. -/
private theorem measured_field_mounted_with (c : Constants) {r₀ limit horizon : ℝ}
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
    (record : Prop → Prop → Prop)
    (save : ∀ {extra windows}, extra → windows → record extra windows)
    (timing : Prop → Prop → Prop)
    (supplyTiming : ∀ {late available}, late → available → timing late available) :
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
      record (test cube visible j₀ S.blocks.a D.e.radius ∧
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
    ∀ (barrier : Barrier) (p₀ q₀ : ℝ), 8 * Real.pi + 2 < p₀ → 5 ≤ q₀ →
    ∀ (δ₀ Cmin : ℕ → ℝ), (∀ k, 0 < δ₀ k) →
    ∀ (available : ℕ → StageDesign → ℕ → Prop) (ready : ℕ → ℕ → Prop),
      (∀ k D, D.A = p₀ → Cmin k ≤ D.C → ∀ᶠ j in atTop, available k D j) →
      (∀ k, ∀ᶠ j in atTop, ready k j) →
    ∃ (maxTime : ℝ) (hmax₀ : 0 < maxTime)
      (design : ℕ → StageDesign) (stage : ℕ → ℕ) (shells : ℕ → OriginalStage),
      (∀ i, pageDate pair barrier i - sourceEnd pair i < maxTime) ∧
      (∀ k, (design k).A = p₀ ∧ Cmin k ≤ (design k).C) ∧
      Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
    ∀ᶠ N : ℕ in atTop, prompt ≤ N ∧
      QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
    ∃ (ℒ : LineLaunch clock N) (E₀ : LineEnergy ℒ c) (Zf : LineFraction E₀.E),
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
    ∀ guardBase : ℝ, ∃ G : LineCompression E₀ Zf, guardBase ≤ G.d.guard.base ∧
    ∀ (W : LineRows c s) {H H' : Hilbert} (Y₀ : Spectral H' Front.Fine) (enter : Between H H'),
      let law := W.labels Y₀ enter
      let ν := law.prod (volume : Measure Space3)
      let raw := QG.Scalar.Binding.NativeRows.residual W.S (QG.Scalar.Binding.NativeSelected.law W.σ) law
    ∃ (R₀ : ∀ j, s.floor ≤ j → completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν)
      (add : ∀ j (hj : s.floor ≤ j),
        (G.split j).positive.range ≃ₗᵢ[ℂ] ↥(spatialSpace law j ⊓ (R₀ j hj).rangeᗮ)),
      (∀ j hj, (∀ u, ‖R₀ j hj u‖ = ‖bandProject G.d j u‖) ∧ (R₀ j hj).range ≤ spatialSpace law j ∧
        ∀ u, R₀ j hj u =ᵐ[ν] RegisteredLineReference.spatialRead j
          (lineBandAnalyse G.d j (lineFractionSpectrum G.d)) (raw.full j) u) ∧
    ∀ (line : Line) (blocks : ℕ → Hilbert) (join : ∀ j, Split completedHilbert line.H (blocks j))
      (put : ∀ j, Iso (blocks j) completedHilbert)
      (apart : ∀ i j, i ≠ j → ∀ u v, ⟪put i u, put j v⟫_ℂ = 0),
      let Zb : RegisteredClockBlocks := ⟨s, line, blocks, join, put, apart⟩
      (∀ j hj, (G.split j).PurePuts Zb j G.d (add j hj) (W.reversal Y₀ enter)) →
    ∀ (V₀ : FactorMap (elementaryBoundary c)) (aux : Set completedHilbert.E),
      Zb.PairPlacement V₀ G.d G.split aux M₀ C₀ t b₀ width start₀ →
    ∃ (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j),
    let V := V₀.trans (lab.factor bins)
    Zb.LaboratoryPlacement V₀ lab bins (Real.sqrt (J₀/2)) ∧
    ∀ P : LineFlights (base c) s,
      (∀ j ≥ s.floor, P.fixedBefore Zb j (μ := law)) → (∀ j ≥ s.floor, P.Optical law j) →
    ∃ sources : ∀ j, s.floor ≤ j → Zb.LineSource P law j,
      (∀ j hj, (sources j hj).negative = (G.split j).negative ∧
        ∀ u, ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 => (sources j hj).fibre u (q.1,t,q.2))
          =ᵐ[ν] ⇑(lineUnwind s j G.d.C (R₀ j hj) (lineAdditional (add j hj)) u t)) ∧
    ∃ Y₁ : LineResolution (Z := Zb) (μ := law) (P := P) sources seed norm QG.Scalar.Binding.radius.b V₀,
    ∀ (nlist : ℕ → ℕ → ℕ)
      (entries : ∀ j k, Fin (nlist j k) → Lp completedHilbert.E 2 (law.prod (volume : Measure ℝ))),
      let data := fun j hj => (sources j hj).data seed norm QG.Scalar.Binding.radius.b
      let reverse := fun j hj => (sources j hj).reverse
      let line := Zb.stoppedLine T law (W.reversal Y₀ enter) (W.positive Y₀ enter) entries data reverse
      (∀ a v, line a (Zb.markedInterval a v) = line a v) ∧
    ∃ O : RegisteredReserveInputs (.marked T),
      O.Q = Zb.Q V₀.map ∧ O.analyse = Zb.markedRead V T line ∧
      (∀ a : Cell, Zb.s.floor ≤ a.dyad → O.analyse a = Zb.markedRead V₀ T line a) ∧
    ∃ R : MountedBank P N design stage shells τ,
      MountedBank.Installs.{u} R pair barrier p₀ q₀ δ₀ hmax₀ available ready ∧
      timing (∀ j ≥ N, RegisteredEmission.InstallsDraw.{u} (stage j) (design (stage j)) j)
        (∀ j ≥ N, available (stage j) (design (stage j)) j ∧ ready (stage j) j) ∧
      (P.F = barrier → sigmaRate barrier ≤ 0.0036 → R.Flights.{u} q₀ δ₀) ∧
    ∀ (U : R.Openings) (read : ∀ t : P.Live, OpeningRead P law (U t)),
      let B := R.raw (max 22 sched.C)
    ∃ slots : B.LineSlots s law,
      R.Series (Z := Zb) (max 22 sched.C) U read slots ∧
      let top := (clock.timing N).1.le
    ∃ (M : Marked.Opening O) (H : M.Bounds),
      M.angle = openingRampAt B.s ∧ M.resolution = Y₁.σ ∧
      (∀ j v, Zb.half V₀.map true j v = v →
        HasSum (fun q => (slots.slices Y₁ top).output j q v) (M.read.column j v)) ∧
      (∀ q z, lineKeyInput c s law (B.s q) z →
        let j := (B.s q).1
        let hj := top.trans (B.floor q)
        let v := ((sources j hj).positiveRead seed norm QG.Scalar.Binding.radius.b V₀).adjoint z
        ‖v‖ = ‖z‖ ∧ M.read.column j v = slots.put q hj z) ∧
      (∀ d j v, v ∈ B.slots d j → M.bank.source.shift v = R.shift v) ∧
      M.generators.generators = B.waves ∧ M.Depths V ∧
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
      ((∀ a q g e, calibrationData a q g e →
          NewtonCalibrationTerminalRMS w (D.background F p (o .final)) a q g e) ∧
        (MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G) ∧
        (let f' := D.factors F p (o .final)
         Canonical.RadialAssignment.Selected w f' ∧ Canonical.Scattering w f' ∧
         Canonical.ScatteringWith true w f' ∧ Canonical.RadialGroup.RadialEnds f' ∧
         Canonical.ExtraRotation.Principal f' ∧ Canonical.Laboratory w) ∧
        (LateAt collision S F p ps G)) ∧
      (∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
        ∀ v, boundedEnergy X e v → U v = v) ∧
      RadialRegistration.FieldTail Q V F.binding F.clockRotation F.occupied F.emission ∧
      DatedAt collision S F p q ps G ∧ SoftAt collision S F p ps G) := by
  obtain ⟨Dbase, seed, norm, even, support, packet, A, ρ, collision, adj, hs, size, paid, hρ,
    b, n, j₀, visible, cube, motion, shell, tends, slow, choose⟩ :=
    measured_field_line_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
      aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
      afterTrial rateAt project test ready record save And And.intro And And.intro
  refine ⟨Dbase, seed, norm, even, support, packet, A, ρ, collision, adj, hs, size, paid, hρ,
    b, n, j₀, visible, cube, motion, shell, tends, slow, onMeasuredBank_mono choose ?_⟩
  intro S Z Y trial result
  obtain ⟨small, unit, install⟩ := result
  refine ⟨small, unit, onKickSlab_mono install ?_⟩
  intro D accepted
  obtain ⟨windows, action, schedule⟩ := accepted
  refine ⟨windows, action, ?_⟩
  intro τ σ hτ hσ start accuracy power tests htests
  obtain ⟨cal, sched, uniform, place⟩ := schedule hτ hσ start accuracy power tests htests
  refine ⟨cal, sched, uniform, ?_⟩
  intro J₀ t b₀ ht hb₀ C₀ width hw
  obtain ⟨M₀, start₀, e, he, starts⟩ := place ht hb₀ C₀ hw
  refine ⟨M₀, start₀, e, he, ?_⟩
  intro pair inputs extra menu prompt
  obtain ⟨clock, floors⟩ := starts pair inputs extra menu prompt
  refine ⟨clock, ?_⟩
  intro barrier p₀ q₀ hp hq δ₀ Cmin hδ₀ available ready supply hready
  let duration i := pageDate pair barrier i - sourceEnd pair i
  let maxTime := 1 + max |duration false| |duration true|
  have hmax₀ : 0 < maxTime := by unfold maxTime; positivity
  have hmax (i : Bool) : duration i < maxTime := by
    refine (le_abs_self _).trans_lt (lt_add_of_pos_of_le zero_lt_one ?_)
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨design, stage, shells, hD, mono, cofinal, sub, bank⟩ :=
    exists_mounted_flight_bank_late.{u} c clock barrier hτ hp hq δ₀ Cmin hδ₀ hmax₀ hmax
      available ready supply hready
  refine ⟨maxTime, hmax₀, design, stage, shells, hmax, hD, mono, cofinal, sub, ?_⟩
  filter_upwards [floors, bank] with N hN original
  obtain ⟨hp, live, ℒ, E₀, Zf, K, Khead, hk, hm, T, prices, firsts⟩ := hN
  refine ⟨hp, live, ℒ, E₀, Zf, K, Khead, hk, hm, T, prices, ?_⟩
  filter_upwards [firsts] with first hf
  refine ⟨hf.1, ?_⟩
  intro modes compact dim tol ht
  obtain ⟨space, species, range, distances⟩ := hf.2 modes compact dim tol ht
  refine ⟨space, species, range, ?_⟩
  intro d d' hd hd'
  obtain ⟨capture, word, soft, paid, extend⟩ := distances d d' hd hd'
  refine ⟨capture, word, ?_⟩
  intro Q s
  refine ⟨soft, paid, ?_⟩
  intro guardBase
  obtain ⟨G, hG, space⟩ := extend guardBase
  refine ⟨G, hG, ?_⟩
  intro W H H' Y₀ enter law ν raw
  obtain ⟨R₀, add, read, place⟩ := space W Y₀ enter
  refine ⟨R₀, add, read, ?_⟩
  intro line blocks join put apart Zb puts V₀ aux pairs
  obtain ⟨P₁, P₂, lab, bins, ext, release⟩ := place line blocks join put apart puts V₀ aux pairs
  refine ⟨P₁, P₂, lab, bins, ?_⟩
  intro V
  refine ⟨ext, ?_⟩
  intro P fixed optics
  obtain ⟨sources, fibres, Y₁, entriesAt⟩ := release P fixed optics
  obtain ⟨R, install, flights⟩ := original.2.2 P
  refine ⟨sources, fibres, Y₁, ?_⟩
  intro nlist entries data reverse stop
  obtain ⟨trim, O, head, analysis, active, openBank⟩ := entriesAt nlist entries
  refine ⟨trim, O, head, analysis, active, R, install,
    supplyTiming original.2.1 original.1, flights, ?_⟩
  intro U rows B
  obtain ⟨slots, series⟩ := R.exists_slots (max 22 sched.C) U rows Y₁
  refine ⟨slots, series, ?_⟩
  intro top
  obtain ⟨M, hM, angle, spec, sum, lift, step, ⟨generated, depths⟩, rest⟩ :=
    openBank R.shift B P.setting_injective P.grid slots
  exact ⟨M, hM, angle, spec, sum, lift, step, generated, depths, rest⟩

/-- Both dated tests and the full spectral bank with the standard Newton rate. -/
abbrev measured_field_mounted (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ) :=
  measured_field_mounted_with.{u} c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (newtonSignedRate c C widths) (fun h => h) (fun _ _ _ _ _ => True)
    (fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨r₀, hr₀, fun _ _ => trivial⟩)
    (fun _ windows => windows) (fun _ windows => windows)
    (fun _ available => available) (fun _ available => available)

end QG.Scalar.Integration.Marked
