import QG.Canonical.BlackHoles.ClockReadings
import QG.Canonical.CommonAdmission
import QG.Canonical.ChargeCeilings
import QG.Canonical.BlackHoles.LogicalStock
import QG.Witness.Frames
import QG.Witness.Processing
import QG.Spectral.Forms
import QG.Recognition.TimeAverage

/-! Admission of idle trials for Theorem 16(vii). The field-only wait and the actual
terminal collection form one request. All radiation restrictions are read after that
collection. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
namespace QG.Canonical.BH.IdleLaw
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.RecordTape
open QG.Recognition QG.Witness

variable {c : Constants} {x : Realized c} {w : Field x}
  {J : ℝ} {F : Barrier} {f : Factors x} {B : System w f J F}
  {i : Bool} {R : ℝ} {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D₀ : Placement Y T} {A : Occupation B} {h : R ≥ A.first}
  {L : Chart D₀} {N : Link D₀ L}

theorem idleEnergyLaw (t : ℝ) (v : x.H.E) :
    x.D.energy.law (elapsed x t v) = x.D.energy.law v := by
  change x.D.energy.law (x.D.S.act (.wait (c.length*t)) v) = _
  rw [x.D.wait, boundedLaw x.D.energy (forwardBB c.hbar (c.length*t))]
  have hn : (fun e => ENNReal.ofReal (‖forward c.hbar (c.length*t) e‖ ^ 2)) = 1 := by
    funext e
    simp [forwardNorm]
  rw [Recognition.weight, hn, withDensity_one]

theorem idleBlankWait (t : ℝ) : elapsed x t x.o = x.o :=
  x.D.S.stationary _

variable (Z : Sorted N A i h)

/-- The request clock is the actual field spectrum on the field leg
of the raw output. Its price before collection uses the input spectrum. -/
structure IdleClock where
  spectrum : Spectrum Z.raw
  project : ∀ S, MeasurableSet S → spectrum.P S = Z.split.left.pull (x.D.energy.P S)

def idleChannel : Channel x.H Z.raw :=
  process Z.collect (elapsed x Z.col).toLinearIsometry

/-- The collector keeps the field and the whole raw record. The terminal
ordering and restrictions of that record are observations of this output. -/
def idleInstrument : Instrument x.H Z.raw Admission.Record Unit :=
  channelFamily (fun _ => idleChannel Z) (fun _ _ => measurable_const)

private def idleStockRequest (C : IdleClock Z) (stock : Density x.H.E) (price : ℝ) : Request x.H where
  port := Z.raw
  outcome := Unit
  background := 0
  stock := stock
  history := (0, 0)
  clock := C.spectrum
  controls := []
  peak := price
  work := 0
  proposed := idleInstrument Z

def idleRequest (C : IdleClock Z) (v : x.H.E) (hv : ‖v‖ = 1) : Request x.H :=
  idleStockRequest Z C (Density.pure v hv) (rawMean x.D.energy v)

def idleLoadedRequest (C : IdleClock Z) (u : Letters.E) (hu : ‖u‖ = 1) : Request x.H :=
  let V := (A.cols i R h).enter
  idleRequest Z C (V u) ((V.norm_map u).trans hu)

/-- The collector receives the logical density after entry, with peak given
by the signed first moment of the entered stock's field-energy law. -/
def idleMixedRequest (C : IdleClock Z) (ρ : Density Letters.E) : Request x.H :=
  let stock := LogicalStock.enter (A.cols i R h).enter ρ
  idleStockRequest Z C stock (firstMoment (LogicalStock.law x.D.energy stock) id)

def idleBlankRequest (C : IdleClock Z) : Request x.H :=
  idleRequest Z C x.o (Cutoffs.vacuumNorm x.D)

/-- The frame of the real field is applied before collection, and extends
through its actual split while retaining the intrinsic record labels. -/
structure IdleFrame (U : Unitary x.H x.H) where
  raw : Unitary Z.raw Z.raw
  pair : ∀ v a, raw (Z.split.pair v a) = Z.split.pair (U v) a

/-- All terminal readings use one finite field wait followed by the
same raw collector. The energy is read before terminal collection. -/
def idleTerminal (I : Native.Index x → Instrument x.H Z.raw Admission.Record Unit) :=
  ∀ j X, ((I j).event (0, 0) Set.univ).pull X =
    pullOp (j.wait (c.length*Z.col)) (Z.collect.pull X)

def idleConvergence : Prop :=
  ∀ L : ℝ, ∀ ε > (0 : ℝ), Native.EventuallyBoth (x := x) fun j =>
    ∀ v ∈ insert x.o ((A.cols i R h).enter '' Metric.closedBall 0 1),
      let f := fun e => (ChargeCeilings.Kind.positive.cap L e : ℂ)
      let u := (x.Q.embed j.site).symm v
      ‖j.wait (c.length*Z.col) v - elapsed x Z.col v‖ < ε ∧
        ‖ev u (j.energy.bounded f) - ev v (x.D.energy.bounded f)‖ < ε

/-- One clock and collector license all entered logical densities and the
separately prepared vacuum, retaining the pure-column charge tests. -/
structure grantedIdle (D : Admission.Rule x) (Z : Sorted N A i h) : Prop where
  licensed : ∃ C : IdleClock Z,
    D.operate (.idle R Z.col i) (idleBlankRequest Z C) (idleTerminal Z) ∧
    (∀ u : Letters.E, ∀ hu : ‖u‖ = 1,
      Integrable (fun e : ℝ => e) (x.D.energy.law ((A.cols i R h).enter u)) ∧
        D.operate (.idle R Z.col i) (idleLoadedRequest Z C u hu) (idleTerminal Z)) ∧
    ∀ ρ : Density Letters.E,
      let req := idleMixedRequest Z C ρ
      Integrable (fun e : ℝ => e) (LogicalStock.law x.D.energy req.stock) ∧
        D.operate (.idle R Z.col i) req (idleTerminal Z)
  native : idleConvergence Z
  frames : ∀ a g, let U := Transport.endMove x a g
    (∀ t v, U (x.wait t v) = x.C.V (g.L (-t, 0)) (U v)) ∧
    U x.o = x.o ∧ Nonempty (IdleFrame Z U)

theorem idleLoadedWait (C : IdleClock Z) (u : Letters.E) (hu : ‖u‖ = 1) (t : ℝ) :
    rawMean x.D.energy (actualAt A i h t u) = (idleLoadedRequest Z C u hu).peak ∧
    (elapsed x t).symm (actualAt A i h t u) = (A.cols i R h).enter u := by
  change rawMean x.D.energy (elapsed x t _) = rawMean x.D.energy _ ∧
    (elapsed x t).symm (elapsed x t _) = _
  exact ⟨congrArg (fun μ => firstMoment μ id) (idleEnergyLaw t _),
    (elapsed x t).symm_apply_apply _⟩

theorem idleBlankPrice (C : IdleClock Z) :
    Integrable (fun e : ℝ => e) (x.D.energy.law x.o) ∧ (idleBlankRequest Z C).peak = 0 :=
  ⟨Spectral.firstMoment x.D.zero, by
    change rawMean x.D.energy x.o = 0
    simpa [rawMean, firstMoment] using (Spectral.operatorPair x.D.zero).symm⟩

theorem idleInstrumentPull (past : Admission.Record) (X : Op Z.raw) :
    ((idleInstrument Z).event past Set.univ).pull X =
      isometry (elapsed x Z.col).toLinearIsometry (Z.collect.pull X) :=
  channelPull _ _ _ _

theorem idleRequestRead (C : IdleClock Z) (v : x.H.E) (hv : ‖v‖ = 1) (X : Op Z.raw) :
    let req := idleRequest Z C v hv
    req.stock.read ((req.proposed.event req.history Set.univ).pull X) =
      ev (elapsed x Z.col v) (Z.collect.pull X) := by
  change (Density.pure v hv).read (((idleInstrument Z).event (0, 0) Set.univ).pull X) = _
  rw [idleInstrumentPull, pureRead, isometry, oneKraus]
  exact sandwichEntry _ _ _ _

def idleTapeRead (U : Op Z.tape.H) : Op Z.raw :=
  Z.split.right.pull (Z.order.pull U)

/-- The raw failure effect is retained before the final tape restriction. -/
def idleFailure : Op Z.raw :=
  Z.split.right.pull (1 - ∑ s ∈ Z.settings, Z.seen s)

theorem idle_reached (C : IdleClock Z) (v : x.H.E) (hv : ‖v‖ = 1) :
    let req := idleRequest Z C v hv
    ∃ ρ : State Z.raw, Reduced ((req.proposed.event req.history Set.univ).pull) req.stock ρ := by
  obtain ⟨ρ, hρ⟩ := channelState (idleChannel Z) (Density.pure v hv)
  refine ⟨ρ, fun X => ?_⟩
  exact (hρ X).symm.trans (congrArg (fun P => (Density.pure v hv).read P)
    (idleInstrumentPull Z (0, 0) X)).symm

theorem idle_loaded_record (C : IdleClock Z) (u : Letters.E) (hu : ‖u‖ = 1)
    {ρ : State Z.raw}
    (r : let req := idleLoadedRequest Z C u hu
      Reduced ((req.proposed.event req.history Set.univ).pull) req.stock ρ)
    (U : Op Z.tape.H) :
    ρ.read (idleTapeRead Z U) = ev u (Z.Y.record.pull U) := by
  calc
    _ = ev (elapsed x Z.col ((A.cols i R h).enter u)) (Z.collect.pull (idleTapeRead Z U)) :=
      (r (idleTapeRead Z U)).trans
        (idleRequestRead Z C _ ((A.cols i R h).enter.norm_map u |>.trans hu) _)
    _ = _ := by
      rw [Z.pass]
      exact (sandwichEntry (actualAt A i h Z.col).toContinuousLinearMap _ u u).symm

theorem idle_blank_record (C : IdleClock Z) {ρ : State Z.raw}
    (r : let req := idleBlankRequest Z C
      Reduced ((req.proposed.event req.history Set.univ).pull) req.stock ρ)
    (U : Op Z.tape.H) :
    ρ.read (idleTapeRead Z U) = Z.Y.blank.read U := by
  calc
    _ = ev (elapsed x Z.col x.o) (Z.collect.pull (idleTapeRead Z U)) :=
      (r (idleTapeRead Z U)).trans
        (idleRequestRead Z C x.o (Cutoffs.vacuumNorm x.D) _)
    _ = _ := by
      rw [idleBlankWait]
      exact (Z.blank U).symm

/-- The last-old read of the already supplied chronology is an observable
of the very same terminal output as the fresh prefixes. -/
theorem idle_lastOld (C : IdleClock Z) {ε δ : ℝ} (hc : chronology Z ε δ)
    (U : Op Z.K) (hU : clockEffect Z U) (hn : ‖U‖ ≤ 1) :
    ∃ V ∈ Z.tape.algebra {Z.lastOld}, ‖V‖ ≤ 1 ∧
      (∀ v, ‖v‖ ≤ 1 → ‖ev (Z.state v) (U-Z.order.pull V)‖ ≤ δ) ∧
      ∀ u : Letters.E, ∀ hu : ‖u‖ = 1, ∀ ρ : State Z.raw,
        (let req := idleLoadedRequest Z C u hu
         Reduced ((req.proposed.event req.history Set.univ).pull) req.stock ρ) →
        ρ.read (idleTapeRead Z V) = ev u (Z.Y.record.pull V) := by
  obtain ⟨V, hV, hnV, hr⟩ := hc.2.1 U hU hn
  exact ⟨V, hV, hnV, hr, fun u hu _ reached => idle_loaded_record Z C u hu reached V⟩

/-- Moving the input field spectrum and the free trajectory together leaves
the quoted price unchanged at every stage of the wait. -/
theorem idleFramePrice (C : IdleClock Z) (U : Unitary x.H x.H)
    (v : x.H.E) (hv : ‖v‖ = 1) (t : ℝ) :
    rawMean (carriedPVM U x.D.energy).spectral (U (elapsed x t v)) =
      (idleRequest Z C v hv).peak := by
  change firstMoment ((carriedPVM U x.D.energy).spectral.law (U (elapsed x t v))) id =
    firstMoment (x.D.energy.law v) id
  rw [Spectral.transportLaw (carried U x.D.energy), idleEnergyLaw]

theorem IdleFrame.clock_graph {U : Unitary x.H x.H} (W : IdleFrame Z U)
    (C : IdleClock Z) (v w : Z.raw.E) :
    Graph C.spectrum.operator v w ↔
      Graph (Spectrum.operator (carriedPVM W.raw C.spectrum).spectral) (W.raw v) (W.raw w) :=
  Spectral.transportGraph (carried W.raw C.spectrum) freqMeas v w

def IdleFrame.instrument {U : Unitary x.H x.H} (W : IdleFrame Z U) :
    Instrument x.H Z.raw Admission.Record Unit :=
  reframe U W.raw (idleInstrument Z)

theorem IdleFrame.event_read {U : Unitary x.H x.H} (W : IdleFrame Z U)
    (s : Admission.Record) (E : Set Unit) (ρ : State x.H) (X : Op Z.raw) :
    (inFrame U ρ).read (((IdleFrame.instrument Z W).event s E).pull X) =
      ρ.read (((idleInstrument Z).event s E).pull (pullOp W.raw X)) :=
  rotatedRead U W.raw (pushed U ρ) _ X

end QG.Canonical.BH.IdleLaw
