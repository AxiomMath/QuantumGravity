import QG.Scalar.Integration.Placement.RegisteredBlockLaboratory
import QG.Scalar.Integration.Experiments.RegisteredBlockHead
import QG.Scalar.Integration.Experiments.RegisteredBlockReadings
import QG.Scalar.Integration.Placement.RegisteredClockInstallation
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCovariance
import QG.Scalar.Measurements.Laboratory.FittedPlan

/-! One marked field with laboratory delivery, the two registered
orders, the critical head estimate and both physical readings. -/

noncomputable section
open Filter Set
open scoped NNReal

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields Scattering QG.Scalar.Laboratory
open Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEnergyOrigin (operating Probe Grants)
open RegisteredEmission (PolygonCopies)
open RegisteredPaidEntry (PaidEntrance)
open RegisteredHead (Mixed fieldPrefix)
open QG.Scalar.Geometry (CalibrationFit)
open Canonical.EmissionCovariance (Data)
open Canonical.MovingProduct (Cell)
open QG.Scalar.Measurements.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ limit horizon : ℝ} (D : RegisteredSlab c r₀ limit horizon)
    {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ} (trial : ChosenTrial S.fit completedSectors b widths C)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)

local notation "J₀" => Barriers.threshold c (D.e.bound * D.e.small)

/-- Choose the reserve thresholds before the clock. Use one late
floor, then choose the calendar at the actual word and old placement.
The signed lists see the extended map, while the full head and all
active coefficients still agree with the original placement. -/
theorem eventually_common {τ : ℝ}
    (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ)
    {ℓ price : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j} (paid : PaidEntrance c ℓ hℓ price)
    {E : ScheduleInputs} {cost : ℕ → ℝ}
    (tests : WindowTests E (einsteinEnergyStageCost c price cost) S.design.windows S.blocks.trialPower)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    (hAdj : A.adjust = 0) (act : FittedFieldAction S.fit) (hη : 0 ≤ η)
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    {layer : ℕ} (hl : 0 < layer) (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high)
    (frozen : UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment))
    {t b₀ : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hb₀ : b₀ ∈ Ioc (0:ℝ) (1/20))
    (C₀ : ℝ) {width : ℕ → ℝ} (hw : subpower atTop r width 0) :
    ∃ (M₀ : ℝ) (start₀ : ℕ), ∀ᶠ N : ℕ in atTop,
    BeforeFrames D collision S trial Y N →
    ∀ {K Khead : ℝ} {T : QG.Scalar.Binding.PrivateBinding.Table sched N} (hK : 17 ≤ K),
    1 ≤ Khead → ∀ prices : TableBounds T K Khead,
    ∀ {s : Schedule}, s.floor = N → ScalarModel.BH.mesh s →
    ∀ {motion : Bool → NewtonLocalGroup c} {first : ℕ} {d d' : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (word : PhysicalWord S Y motion s first d d' shell),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    ∀ (V₀ : FactorMap (elementaryBoundary c)) (Zb : RegisteredClockBlocks), Zb.s = s →
    ∀ (g₀ : Guard.Cut (base c) Zb.s J₀) (aux : Set completedHilbert.E),
      Zb.OriginalPlacement V₀ g₀ aux M₀ C₀ t b₀ width start₀ →
    ∃ (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j),
    let V := V₀.trans (lab.factor bins)
    Zb.LaboratoryPlacement V₀ lab bins (Real.sqrt (J₀/2)) ∧
    ∀ (line : ∀ a : Cell, Between (Zb.H a.dyad) (QG.Scalar.Binding.OccupiedSynthesis.E c N a)),
      (∀ (j : ℕ) (u : (Zb.H j).E) (z : Finset Cell),
        ∑ a ∈ z, ‖if ha : a.dyad = j then
          line a (cast (congrArg (fun k => (Zb.H k).E) ha.symm) u) else 0‖ ^ 2 ≤ ‖u‖ ^ 2) →
      QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := base c) (n := N) (Zb.rawLineRead line) →
      (∀ j, Zb.s.floor ≤ j → Zb.PutActions c j) →
    ∃ O : RegisteredReserveInputs (.marked T),
      O.Q = Zb.Q V₀.map ∧ O.analyse = Zb.markedRead V T line ∧
      (∀ a : Cell, Zb.s.floor ≤ a.dyad → O.analyse a = Zb.markedRead V₀ T line a) ∧
    ∀ (M : Marked.Opening O)
      (copies : PolygonCopies M.generators (max 22 sched.C) N)
      (admitted : ∀ j, Data (x := (elementaryInputs c).witness) (M.read.column j))
      (cosine : ∀ j, Data (x := (elementaryInputs c).witness)
        ((M.resolution j).bounded (fun t => (Real.cos (M.angle t) : ℂ)) * O.Q j))
      (sine : ∀ j, Data (x := (elementaryInputs c).witness)
        ((M.resolution j).bounded (fun t => (Real.sin (M.angle t) : ℂ)) * O.Q j))
      (bud : ℕ → ℝ≥0) (families : ℕ → Set (Unitary completedHilbert completedHilbert))
      (pieces stockSize length : ℕ → ℕ), (∀ i, PrecompactUnitaryFamily (families i)) →
    let H := M.bounds hK prices.depths copies.tuples admitted cosine sine
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
    let F := M.family H (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V)
    FrameTests S bud (fun i => fieldUnits F ∪ families i) pieces stockSize length σ
      (einsteinTable c ℓ hℓ) U massFloor ∧ U.fit.flat = trial.trial.joint ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let q := (registeredPlans F m k).2
      let o := operating S F ps G
      let x := D.final F p (o .final)
      waveConclusion S F p q ps G ∧
      x.Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
      RegisteredProductOrders F ∧ RegisteredCutOrders (D.stopped F q (o .stopped)) ∧
      lab.Installed (QG.Scalar.Measurements.Laboratory.registered D F p (o .final)) ∧
      (∀ l ≥ (1 : ℝ), ∀ v z : completedHilbert.E,
        Graph ((base c).F.energy.power (23/15)) v z →
        let u : completedHilbert.E := completedSectors.scaling l v
        let a : completedHilbert.E := F.binding.map.symm ((fieldPrefix F).symm u)
        let fixed : completedHilbert.E := T.fixed.fixed a
        let rest : completedHilbert.E :=
          F.emission.map.symm (F.occupied.map.symm (F.clockRotation.map (a - fixed)))
        x.J.symm u = fixed + rest ∧ Mixed c fixed (4*Khead*(4/c.mass)^(23/15 : ℝ)*‖z‖)) ∧
      NewtonAt D collision S trial Y s d F p (o .final) ∧
      (Function.Injective copies.s →
        (∀ key, let v := copies.s key
          v.2.2 ≤ 1/16 ∧ (∃ n : ℤ, v.2.1 = n * weight s v.1) ∧ ∃ m : ℕ, v.2.2 = m * s.ζ v.1) →
        (∀ key, uniformFrames (copies.μ key)) →
        (∀ key, (copies.chart key).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) →
        RadialRegistration.FieldTail Q V F.binding F.clockRotation F.occupied F.emission ∧
          Marked.DatedAt collision S F p q ps G) := by
  obtain ⟨M₀, start₀, extend⟩ := RegisteredClockBlocks.exists_labPlacement c
    (Barriers.threshold_pos c (D.e.bound * D.e.small)) ht hb₀ C₀ hw
  refine ⟨M₀, start₀, ?_⟩
  filter_upwards [eventually_labFixes c (max 22 sched.C),
    eventually_blockReadings D collision S trial Y hAdj act hη] with N fixes applied
  intro ready K Khead T hK hKhead prices s hs mesh motion first d d' shell word Q
    V₀ Zb hz g₀ aux old
  have hf : N = Zb.s.floor := by rw [hz, hs]
  obtain ⟨P₁, P₂, lab, bins, square, plan⟩ :=
    fitted_plan collision S hm hh hl hStart frozen Z Q V₀ word.joint old.joint _
      (Real.sqrt_nonneg (J₀/2))
  let V := V₀.trans (lab.factor bins)
  have place := extend Zb V₀ g₀ aux (prices.floor.trans hf.le) old lab bins square
  refine ⟨P₁, P₂, lab, bins, place, ?_⟩
  intro line budget cov actions
  let covariance := Zb.markedRead_covariance line cov V T
  let O := Zb.markedFromLine V T line budget covariance (place.carrier.shell actions place.recoil)
    (@prices.fixed)
  have head : O.Q = Zb.Q V.map := rfl
  refine ⟨O, head.trans place.head, rfl,
    markedRead_extension Zb V₀ (lab.factor bins) T line place.puts, ?_⟩
  intro M copies admitted cosine sine bud families pieces stockSize length hExtra H
  obtain ⟨U, hU, _, _, signed, flat, _, regular, _, registrations⟩ :=
    ready.install hK prices hs word paid tests hσ cal hm hh hl hStart V M copies
      admitted cosine sine bud families pieces stockSize length hExtra
  refine ⟨U, hU, signed, flat, ?_⟩
  intro m k ps G p q o x
  obtain ⟨waves, _, same, _⟩ := registrations m k ps G
  obtain ⟨product, stopped, installed⟩ := M.blockLaboratory S cal (S.bounds U hU) Z Q V₀
    lab bins H m k ps G D (plan U hU) fixes hK prices copies Zb place head word.joint word.bands
  have split := M.calibrated_head S cal (S.bounds U hU) Z Q V H m k ps G D
    (place.strips N) regular hKhead prices
  obtain ⟨nw, dated⟩ :=
    applied cal hU word hK prices M H V copies m k ps G Zb hf.le hz place.carrier head place.square
  have backward : PowerOrderOn (base c).F.energy V.map.symm univ 1 (5/6) := by
    simpa only [show (5/6 : ℝ) + 1/6 = 1 by norm_num] using place.inverse (5/6) (1/6)
      (by norm_num) (by norm_num)
  obtain ⟨R, action, puts⟩ := place.auxiliary
  exact ⟨waves, same, product, stopped, installed, split, nw (place.forward _ (by norm_num)) backward,
    dated mesh place.escape R action puts place.low⟩

end QG.Scalar.Integration.Marked
