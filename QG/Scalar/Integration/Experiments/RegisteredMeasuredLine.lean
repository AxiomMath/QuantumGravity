import QG.Scalar.Integration.ClockLines.RegisteredLinePlacement
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineRowResolution
import QG.Scalar.Integration.ClockLines.RegisteredLineSlots
import QG.Scalar.Integration.Experiments.RegisteredMeasuredField
import QG.Scalar.Integration.Emission.RegisteredMarkedDepths
import QG.Scalar.Scattering.Theorem5Slab
import QG.Scalar.Measurements.Laboratory.Theorem6

/-! Choose the signed resolution from the two spatial summands of the
actual compression, with the same word, table, placement and upper frame
for the measured Newton and scattering experiments. -/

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
open private onMeasuredBank onMeasuredBank_mono from QG.Scalar.Integration.Experiments.RegisteredMeasuredBank
open private onKickSlab onKickSlab_mono from QG.Scalar.Integration.Experiments.RegisteredMeasuredField
open private measured_field_with from QG.Scalar.Integration.Experiments.RegisteredMeasuredField

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private theorem slot_column {c : Constants} {Z : RegisteredClockBlocks}
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j}
    {g : 𝓢(ℝ, ℝ)} {hg : (∫ z : ℝ, (g z)^2) = 1} {b : ℝ}
    {V : FactorMap (elementaryBoundary c)}
    (Y : LineResolution A g hg b V)
    {N : ℕ} (top : Z.s.floor ≤ N) {C : ℝ} {IZ : Iso completedHilbert completedHilbert}
    (D : RawCopies (elementaryInputs c).witness IZ C N) (one : Function.Injective D.s)
    (slots : D.LineSlots Z.s μ) (column : ℕ → Op completedHilbert)
    (sum : ∀ j v, Z.half V.map true j v = v →
      HasSum (fun q => (slots.slices Y top).output j q v) (column j v)) :
    ∀ q z, lineKeyInput c Z.s μ (D.s q) z →
      let j := (D.s q).1
      let h := top.trans (D.floor q)
      let v := ((A j h).positiveRead g hg b V).adjoint z
      ‖v‖ = ‖z‖ ∧ column j v = slots.put q h z := by
  intro q z hz
  exact ⟨(slots.on_key Y top q z hz).2.1, slots.column_on_key Y top one sum q z hz⟩

/-- The floor precedes the two distance floors and allows any later
guard request. Spatial rows and the complement precede the clock puts.
The laboratory extends the placement before the optical tests. The
same coefficient supplies the two stopped signs, the opening events
and the full action at each polygon key. -/
private theorem measured_field_line_with (c : Constants) {r₀ limit horizon : ℝ}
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
    (retain : Prop → Prop → Prop) (keep : ∀ {test rest}, test → rest → retain test rest)
    (report : Prop → Prop → Prop) (use : ∀ {measured late}, measured → late → report measured late) :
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
    ∀ (IZ : Iso completedHilbert completedHilbert) (B : RawCopies (base c) IZ (max 22 sched.C) N),
      Function.Injective B.s →
      (∀ key, let v := B.s key
        v.2.2 ≤ 1/16 ∧ (∃ n : ℤ, v.2.1 = n * weight s v.1) ∧ ∃ m : ℕ, v.2.2 = m * s.ζ v.1) →
    ∀ slots : B.LineSlots s law,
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
      (∀ d j v, v ∈ B.slots d j → M.bank.source.shift v = IZ v) ∧
    retain (M.generators.generators = B.waves ∧ M.Depths V)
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
        report
          (let f' := D.factors F p (o .final)
           Canonical.RadialAssignment.Selected w f' ∧ Canonical.Scattering w f' ∧
           Canonical.ScatteringWith true w f' ∧ Canonical.RadialGroup.RadialEnds f' ∧
           Canonical.ExtraRotation.Principal f' ∧ Canonical.Laboratory w)
          (LateAt collision S F p ps G)) ∧
      (∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
        ∀ v, boundedEnergy X e v → U v = v) ∧
      RadialRegistration.FieldTail Q V F.binding F.clockRotation F.occupied F.emission ∧
      DatedAt collision S F p q ps G ∧ SoftAt collision S F p ps G) := by
  obtain ⟨Dbase, seed, norm, even, support, packet, A, ρ, collision, adj, hs, size, paid, hρ,
    b, n, j₀, visible, cube, motion, shell, tends, slow, choose⟩ :=
    measured_field_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
      aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
      afterTrial rateAt project test ready (LineFloor c) (fun h => h) And And.intro
      (fun w B _ late =>
        (∀ a q f V, calibrationData a q f V → NewtonCalibrationTerminalRMS w B a q f V) ∧
        (MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G) ∧ late)
      (by
        intro x w B shell late low terminal experiments dated
        exact ⟨terminal, experiments, dated⟩)
  refine ⟨Dbase, seed, norm, even, support, packet, A, ρ, collision, adj, hs, size, paid, hρ,
    b, n, j₀, visible, cube, motion, shell, tends, slow, onMeasuredBank_mono choose ?_⟩
  intro S Z Y trial result
  obtain ⟨small, unit, install⟩ := result
  refine ⟨small, unit, onKickSlab_mono install ?_⟩
  intro D accepted
  obtain ⟨⟨extra, windows⟩, action, schedule⟩ := accepted
  refine ⟨save extra windows, action, ?_⟩
  intro τ σ hτ hσ start accuracy power tests htests
  obtain ⟨cal, sched, uniform, place⟩ := schedule hτ hσ start accuracy power tests htests
  refine ⟨cal, sched, uniform, ?_⟩
  intro J₀ t b₀ ht hb₀ C₀ width hw
  obtain ⟨M₀, start₀, e, he, starts⟩ := place ht hb₀ C₀ hw
  obtain ⟨M₁, start₁, allDepths⟩ := exists_depths c J₀ ht hb₀ C₀ hw M₀ start₀ sched
  refine ⟨M₁, start₁, e, he, ?_⟩
  intro pair inputs extra menu prompt
  obtain ⟨clock, floors⟩ := starts pair inputs extra menu prompt
  refine ⟨clock, ?_⟩
  filter_upwards [floors, allDepths] with N hN depth
  obtain ⟨hp, ⟨live, ℒ, E₀, Zf, guard⟩, K, Khead, hk, hm, T, prices, firsts⟩ := hN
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
  obtain ⟨G, hG⟩ := guard guardBase
  refine ⟨G, hG, ?_⟩
  intro W H H' Y₀ enter law ν raw
  obtain ⟨R₀, add, read, place⟩ := G.placed W Y₀ enter
  refine ⟨R₀, add, read, ?_⟩
  intro line blocks join put apart Zb puts V₀ aux pairs
  obtain ⟨_, old, release⟩ := place line blocks join put apart puts
  obtain ⟨prior, protectedAt⟩ := depth Zb V₀ G.d.guard aux
    (prices.floor.trans (clock.timing N).1.ge) (old V₀ aux M₁ C₀ t b₀ width start₁ pairs)
  obtain ⟨P₁, P₂, lab, bins, ext, serve⟩ := extend V₀ Zb rfl G.d.guard aux prior
  refine ⟨P₁, P₂, lab, bins, ?_⟩
  intro V
  refine ⟨ext, ?_⟩
  intro P fixed optics
  obtain ⟨sources, fibres⟩ := release P fixed optics
  let Y₁ := W.resolution Zb Y₀ enter G.d G.events G.terms G.split R₀ add read puts sources
    (fun j hj => (fibres j hj).2) seed norm QG.Scalar.Binding.radius.b V₀
  refine ⟨sources, fibres, Y₁, ?_⟩
  intro nlist entries data reverse stop
  obtain ⟨trim, O, head, analysis, active, openBank⟩ :=
    serve law (W.reversal Y₀ enter) (W.positive Y₀ enter) nlist entries P sources
  refine ⟨trim, O, head, analysis, active, ?_⟩
  intro IZ B one grid slots top
  obtain ⟨M, hM, angle, spec, sum, shift, generated, frame⟩ :=
    openBank IZ B Y₁.σ one grid Y₁.events Y₁.cuts Y₁.labels (slots.slices Y₁ top)
  refine ⟨M, hM, angle, spec, sum, slot_column Y₁ top B one slots M.read.column sum, shift,
    keep ⟨generated, protectedAt lab bins ext O head B M generated⟩ ?_⟩
  intro bud families pieces stockSize length hExtra
  obtain ⟨U, hU, fixed, tests, flat, registered⟩ := frame bud families pieces stockSize length hExtra
  refine ⟨U, hU, ?_⟩
  intro F
  refine ⟨fixed, tests, flat, ?_⟩
  intro m k ps grants p q o w x X f
  obtain ⟨waves, same, product, stopped, split, h, delivery, orders, newton, gate,
    ⟨terminal, measured, late⟩, fixes, tail, dated, soft⟩ := registered m k ps grants
  obtain ⟨_, _, _, _mesh, _low, _upper, _cut, _bands, _graphs, _prescription,
    _dated, _hard, _five, _both, _fast, _soft, _selected, _article, _book, charts⟩ :=
    S.theoremFiveOnSlab collision F p ps grants Z Q rfl late he fixes
  obtain ⟨selected, article, book, ends, principal⟩ := charts D
  exact ⟨waves, same, product, stopped, split, h, delivery, orders, newton, gate,
    ⟨terminal, measured, use ⟨selected, article, book, ends, principal, h.conclusions.1⟩ late⟩,
    fixes, tail, dated, soft⟩

/-- The measured field and both experiments on the original line. -/
abbrev measured_field_line (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ) :=
  measured_field_line_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (newtonSignedRate c C widths) (fun h => h) (fun _ _ _ _ _ => True)
    (fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨r₀, hr₀, fun _ _ => trivial⟩)
    (fun _ windows => windows) (fun _ windows => windows)
    (fun _ rest => rest) (fun _ rest => rest)
    (fun _ late => late) (fun _ late => late)

/-- In the same selection retain the generator equality and earlier
placement at every depth, before the frame and both cut plans. -/
abbrev measured_field_depths (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ) :=
  measured_field_line_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (newtonSignedRate c C widths) (fun h => h) (fun _ _ _ _ _ => True)
    (fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨r₀, hr₀, fun _ _ => trivial⟩)
    (fun _ windows => windows) (fun _ windows => windows)
    And And.intro
    (fun _ late => late) (fun _ late => late)

/-- The measured Newton law, both scattering statements and the installed
laboratory on the same chart, retaining the original positive lifts and
all levels of the marked bank. -/
abbrev measured_field_experiments (c : Constants) {r₀ limit horizon : ℝ}
    (hr₀ : 0 < r₀) (hlimit : 0 < limit) (hhorizon : 0 < horizon)
    (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < cap)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (hl : 0 < layer) (highFloor floor : ℝ) :=
  measured_field_line_with c hr₀ hlimit hhorizon T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
    aCap massFloor ha hm tariff E widths cost hL ℓ hℓ hε hη hδ fast layer hl highFloor floor
    false (newtonSignedRate c C widths) (fun h => h) (fun _ _ _ _ _ => True)
    (fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨r₀, hr₀, fun _ _ => trivial⟩)
    (fun _ windows => windows) (fun _ windows => windows)
    And And.intro
    And And.intro

end QG.Scalar.Integration.Marked
