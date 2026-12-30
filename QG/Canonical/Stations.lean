import QG.ScalarModel.Pilot
import QG.Canonical.Faces
import QG.Canonical.StationPower
import QG.Canonical.StationPlacement
import QG.Canonical.StationRows
import QG.Canonical.Impulse
import QG.Canonical.StationSources
import QG.Canonical.StationFlags
import QG.Canonical.MarkRead
import QG.Canonical.FlagStock

/-! Theorems 9 and 10 · The common station geometry, channels, costs and pilot survey on
the null boundary. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Stations
open QG.ScalarModel.Null QG.Canonical.Null Shares
namespace Stations
open QG.ScalarModel.Stations
variable {c : Constants} {x : Realized c} {e : Background x} {b : ℝ} {H : Harmonics}
variable {χ : Test} {N : ℕ}

structure Prior (e : Background x) (χ : Test) (b : ℝ) (H : Harmonics) where
  center : Param
  radius : ℝ
  positive : 0 < radius ∧ radius < center.1 ∧ radius < center.2
  C : ℝ
  lower : 1 ≤ C
  z : Param → Label
  seed : ∀ θ ∈ Metric.closedBall center radius, Seed c χ θ (z θ)
  D : ∀ θ, Diamond e b (z θ)
  common : ∃ I : Set ℝ, ∃ U : Set Four, IsOpen I ∧ IsOpen U ∧
    ∀ θ ∈ Metric.closedBall center radius,
      let d := D θ
      Set.Icc d.past d.future ⊆ I ∧ I ⊆ d.slab ∧ closure d.domain ⊆ U ∧
        regularCollar d.g I U ∧ ∀ a ∈ d.patch, ∀ n : Space3, ‖n‖ = 1 → radialMap d.q a n ∈ U
  right : ∀ θ ∈ Metric.closedBall center radius, Inverse H (D θ) true C
  fullRank : ∀ θ ∈ Metric.closedBall center radius,
    let f := fun y => faceSlopes (D y).g b
    DifferentiableAt ℝ f θ ∧ (fderiv ℝ f θ).ker = ⊥
  layer : Band
  interior : ∀ θ ∈ Metric.closedBall center radius,
    closure layer.range ⊆ Set.Ioo 0 (D θ).B
  disks : Fin 5 → Disk
  apart : Pairwise fun i j => Disjoint (disks i).region (disks j).region
  time : ℝ
  future : 0 < time ∧ ∀ θ ∈ Metric.closedBall center radius, Set.Icc 0 time ⊆ (D θ).slab

def Prior.box (P : Prior e χ b H) := Metric.closedBall P.center P.radius

def Prior.collar (P : Prior e χ b H) : Set Four := P.common.choose_spec.choose

variable (w : Field x) (S : History → Tangent) (P : Prior e χ b H)
variable {k : Scale N} {C₅ : Encoder}

def patchAt (θ : P.box) (L t : ℝ) (mask : Mask) :=
  generated (⋃ i ∈ mask, atMark w (P.right θ.val θ.property) S L t
    (patch H (P.D θ.val) P.layer.range (P.disks i)))

def blank (θ : P.box) (L : ℝ) (ρ : State x.H) :=
  ∀ A, ρ.read A = ev (entrance w (P.z θ.val) L x.o) A

def held (θ : P.box) (L t : ℝ) (Y : Profile) :=
  dilate L ((S [(P.z θ.val,t)]).direct ((P.right θ.val θ.property).f Y))

structure Slots (P : Prior e χ b H) (k : Scale N) where
  layout : StationRows.Layout k
  rowSample : P.box → layout.Ports → Bool → Profile
  rowShape : ∀ θ i s, rowSample θ i s ∈
    patch H (P.D θ.val) P.layer.range (P.disks i.2.2) ∧
    (∀ j, j.type ≠ .odd → rowSample θ i s j = 0)
  sample : P.box → k.Ports → Bool → Profile
  mixed : ∀ θ i s, sample θ i s = layout.selected (fun j => rowSample θ j s) i
  shape : ∀ θ i s, sample θ i s ∈
    patch H (P.D θ.val) P.layer.range (P.disks i.2.2) ∧
    (∀ j, j.type ≠ .odd → sample θ i s j = 0)
  date : Fin layout.rows → ℝ
  reserved : ∀ i, date i ∈ Set.Ioo 0 P.time
  ordered : StrictMono date

def uses (A : Slots P k) (θ : P.box) (L t : ℝ)
    (ideal : k.Ports × Bool → Amp) :=
  ∀ i s, ideal (i,s) = held S P θ L t (A.sample θ i s)

/-- Undo the physical dilation and return the held group to the equator. The group inherits the same moving background as its actual drive. -/
def returnedGroup {ι : Type} [Fintype ι] (S : History → Tangent) (z : Label) (L t : ℝ)
    (T : OscFrame w ι) (I : Finset ι) (s : ℝ) (j : StationFlags.AxisIndex {i // i ∈ I}) : Amp :=
  (S [(z,t+s)]).inverse (dilate L⁻¹ (StationFlags.axis T (j.1.val,j.2)))

structure Writer (w : Field x) (S : History → Tangent) (P : Prior e χ b H)
    (A : Slots P k) (E : Code k C₅) (θ : P.box) (L C : ℝ) where
  σ : ℝ
  h : ℝ → ℝ
  length : let a := k.s*b/((N:ℝ)*k.m)
           a/C ≤ 2*σ ∧ 2*σ ≤ C*a ∧ pulse h σ ∧ 3*σ < P.time
  lab : Apparatus x
  T : OscFrame w k.Ports
  ideal : k.Ports × Bool → Amp
  central : uses S P A θ L (2*σ) ideal
  selectedAxes : ∀ i s,
    ideal (i,s) =ᵐ[volume]
      A.layout.selected (fun j => held S P θ L (2*σ) (A.rowSample θ j s)) i
  sources : A.layout.Ports → Bool → StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ
  sourceSites : ∀ j s, ∃ ε > (0:ℝ), ∀ t ∈ Set.Icc (2*σ-σ) (2*σ+σ),
    t ∈ (P.D θ.val).slab ∧ ∀ y ∈ (sources j s).footprint t,
      Metric.ball (t,y) ε ⊆ (P.D θ.val).domain
  approximationError : ℝ
  installed : StationSources.corrected b L approximationError ideal
    (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1)
    (fun i => if i.2 then T.p i.1 else T.q i.1)
  R : Columns lab.equipment (RegisterIndex k)
  ports : Pull k.Message lab.equipment
  fresh : EncodedStock E R ports
  V : Fin k.s → Op lab.H
  cuts : ∀ j, exchangeCut lab T R (groupAt k j none) (j,none)
    ⌊C*k.m/k.s⌋₊ (V j)
  encoded : Iso k.Message lab.equipment
  encodedPull : ports = isometry encoded
  letterMoments : StationFlags.LetterMoments R encoded
  sharp : Fin k.s → Unitary lab.H lab.H
  sharpAtCentre : ∀ j, StationFlags.Sharp lab T R (groupAt k j none) (j,none) (sharp j)
  quadratic : ∀ j, StationFlags.Central (w := w) lab
    (returnedGroup w S (P.z θ.val) L (2*σ) T (groupAt k j none))
  returned : ∀ j, StationFlags.Return lab T (groupAt k j none)
    (returnedGroup w S (P.z θ.val) L (2*σ) T (groupAt k j none))
  battery : ∀ j : Fin k.s, StationFlags.Flag lab R (j,none) L
  finishedFlag : ∀ j, StationFlags.Exit (battery j)
  beforeMean : Fin k.s → ℝ
  afterMean : Fin k.s → ℝ
  meanAtCentre : ∀ j (v : k.Message.E), ‖v‖ = 1 →
    let u := lab.split.pair x.o (encoded v)
    StationFlags.holds (battery j) (battery j).incoming.vector u ∧
      (quadratic j).mean u (beforeMean j) ∧ (quadratic j).mean (pullOp (returned j).identify (unitaryOp (sharp j)) u) (afterMean j)
  levels : ∀ j,
    let scale := (N:ℝ)*k.m/(b*k.s)
    let gap := beforeMean j-afterMean j
    scale/C ≤ gap ∧ gap ≤ C*scale ∧ (battery j).incomingEnergy = gap ∧ (finishedFlag j).energy = 0
  sharpLevels : ∀ j, StationFlags.ChangesLevel (battery j) (finishedFlag j) (unitaryOp (sharp j))
  cutLevels : ∀ j, StationFlags.ChangesLevel (battery j) (finishedFlag j) (V j)
  flagIncoming : FlagStock.Incoming R
  flagStock : FlagStock.Bank flagIncoming (fun j : Fin k.s => (j,none)) battery finishedFlag
  flagStockStart : ports flagIncoming.projection = 1
  flagExchange : ∀ j, flagStock.Exchange T (groupAt k j none) j ⌊C*k.m/k.s⌋₊
    (unitaryOp (sharp j)) (V j)
  flagPreserved : ∀ j,
    FlagStock.PreservesOther battery finishedFlag j (unitaryOp (sharp j)) ∧
    FlagStock.PreservesOther battery finishedFlag j (V j)
  F : ℝ → Op lab.H
  program : F = envelope c L (2*σ) σ h (∑ j, (1+V j))
  field : State x.H
  prepared : blank w P θ L field
  start : Pull k.Message lab.H
  initial : initializeStock lab start field ports
  U : ℝ → Unitary lab.H lab.H
  actual : Evolved lab F 0 (3*L*σ) U

variable {w S P} {A : Slots P k} {E : Code k C₅} {θ : P.box} {L C : ℝ}
def Writer.written (W : Writer w S P A E θ L C) :=
  W.start ∘ pullOp (W.U (3*L*W.σ))
def Writer.fieldMap (W : Writer w S P A E θ L C) :=
  W.written ∘ W.lab.split.left.pull

def Writer.readAt (W : Writer w S P A E θ L C) (t : ℝ) :=
  W.written ∘ pullOp (W.lab.free (L*(t-3*W.σ)))

def Writer.powerPrefix (W : Writer w S P A E θ L C) (t : ℝ) : Pull k.Message W.lab.H :=
  W.start ∘ pullOp (W.U t)

def Writer.powerBill (W : Writer w S P A E θ L C) (ρ : State k.Message) (t : ℝ) : ℝ≥0∞ :=
  billedWork W.F W.powerPrefix ρ 0 (3*L*W.σ) t

def Writer.price (W : Writer w S P A E θ L C) : Prop :=
  let base := stateMean W.field x.D.energy
  let work := C*c.hbar*(N:ℝ)^4/(L*b)
  L/C ≤ base ∧ base ≤ C*L ∧
    (∀ ρ, ∃ σ, Reduced W.ports ρ σ ∧ MeanBound σ W.lab.A work) ∧
    PowerTrace W.F W.powerPrefix 0 (3*L*W.σ) ∧
    ∀ t ∈ Set.Icc 0 (3*L*W.σ), ∀ ρ : State k.Message,
      W.powerBill ρ t ≤ ENNReal.ofReal work ∧
      ∃ σ, Reduced (W.powerPrefix t) ρ σ ∧ TotalPrice W.lab σ (base + work) ∧
        |(σ.read (W.F t)).re| ≤ work

end Stations

end Stations

section PilotSignals
open QG.ScalarModel.Null QG.Canonical.Null Shares
namespace Stations
open QG.ScalarModel.Stations

variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Prior e χ b H}

variable {L : ℝ}

open StationSources

def EndpointWindow (P : Prior e χ b H) (disk : Fin 5) (N : ℕ) (C K ε : ℝ)
    (a : Arm w L) (prediction : P.box) (y p : ℝ → Space3) (u : ℝ → ℝ)
    (d : ℝ) (F : BumpFrame w) (band : Annulus) : Prop :=
  let G := P.D prediction.val
  let O := P.disks disk
  let dates := bumpDates u d
  d ∈ Set.Icc a.start a.stop ∧ dates ⊆ Set.Icc a.start a.stop ∧
  0 < F.n ∧ (F.n : ℝ) ≤ C*(N:ℝ)^(3/4:ℝ) ∧
  (∀ j, F.frame.q j = dilate L (F.q K j) ∧ F.frame.p j = dilate L (F.p K j)) ∧
  (∀ t ∈ dates, a.cut t = F.cut ∧
    a.axis t ∈ Submodule.span ℝ (Set.range (F.q K) ∪ Set.range (F.p K)) ∧
    a.axis t = PilotSettings.synthesis (F.q K) (F.p K) (F.coefficients t) ∧
    PilotSettings.linearCut F.frame (F.coefficients t)
      (C*a.P) F.cut (F.cut * a.generator t * F.cut)) ∧
  (∀ y v, F.cut (F.frame.V y v) = if (∑ j, y j) ≤ C*a.P then F.frame.V y v else 0) ∧
  ∀ j, tensorSite (F.tensor j) ⊆ Metric.ball (y d) (C/N) ∧
    frequencyTail ε (pairedCarriers (p d) (C*K/N)) (F.q K j) ∧
    frequencyTail ε (pairedCarriers (p d) (C*K/N)) (F.p K j) ∧
    angularTail H ε band (F.q K j) ∧ angularTail H ε band (F.p K j) ∧
    StationPlacement.fits G G.domain (Set.Ioc 0 G.rim) O (C*b/N) dates
      (fun _ => tensorSite (F.tensor j))

def Window (P : Prior e χ b H) (disk : Fin 5) (N : ℕ) (C K ε : ℝ) (h₀ : ℝ → ℝ)
    (design : PilotSettings.Design) (i : Fin 6) (a : Arm w L) (prediction : P.box) (launch : Space3 × Space3)
    (site : PilotSite w) (band : Annulus) :=
  let τ := a.stop-a.start
  let G := P.D prediction.val
  let O := P.disks disk
  let scale := if i.val < 2 then K else K / Real.sqrt N
  a.P = levels N i K ∧ frequency N i / C ≤ K ∧ K ≤ C*frequency N i ∧
  scale/C ≤ band.low ∧ (band.high : ℝ) ≤ C*scale ∧
  match site with
  | .rim f y p =>
    i.val < 2 ∧ (∀ t, a.cut t = 1) ∧ gridScale N/(C*K) ≤ τ ∧ τ ≤ C*gridScale N/K ∧
    a.h = (fun t => h₀ ((t-a.start)/τ)/τ) ∧
    K*τ = design.rimX (decide (i ≠ 0))*gridScale N ∧
    (∀ t, a.generator t = (w.Φ (dilate L (a.axis t))).bounded
      (fun r => ↑(Real.sqrt a.P * design.saturation (r/Real.sqrt a.P)))) ∧
    flat (f,0) (f,0) = 1 ∧ tensorSite f ⊆ Metric.ball y (C/N) ∧
    ‖y‖ < b ∧ b - ‖y‖ ≤ C/N ∧ StationPlacement.direction y ∈ O.region ∧
    ‖p‖ = K ∧ ⟪y,p⟫_ℝ = 0 ∧
    (∀ t, a.axis t = if i = 0 then Real.sqrt (c.hbar/K) • amplitude c.hbar ((f,0),0)
      else Real.sqrt (c.hbar*K) • amplitude c.hbar (0,f,0)) ∧
    frequencyTail ε (pairedCarriers p (K/4)) (a.axis a.start) ∧
    angularTail H ε band (a.axis a.start) ∧
    StationPlacement.fits G G.domain (Set.Ioc 0 G.rim) O (C*b/N) (tsupport a.h)
      (fun _ => tensorSite f)
  | .grazing y p u date E =>
    (∀ b₀ : Bool, EndpointWindow P disk N C K ε a prediction y p u (date b₀) (E b₀) band) ∧
    2 ≤ i.val ∧ 1/C ≤ τ ∧ armPair u (date false) (date true) a.h ∧
    1/C ≤ date true - date false ∧
    tsupport u ⊆ Metric.ball 0 (C/N) ∧
    Disjoint (bumpDates u (date false)) (bumpDates u (date true)) ∧
    ray G.g 0 a.stop y p ∧ y 0 = launch.1 ∧ p 0 = launch.2 ∧
    1/(C*N) ≤ b-‖y 0‖ ∧ b-‖y 0‖ ≤ C/N ∧ ‖p 0‖ = K ∧ ⟪y 0,p 0⟫_ℝ < 0 ∧
    (let f := 1 - (⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2
     1/(C*N) ≤ f ∧ f ≤ C/N) ∧
    (∃ η > (0:ℝ), ∀ t ∈ Set.Icc a.start a.stop,
      K/C ≤ ‖p t‖ ∧ ‖p t‖ ≤ C*K ∧ Metric.ball (StationPlacement.direction (y t)) η ⊆ O.region) ∧
    u = design.endBump N i ∧ b-‖y 0‖ = design.depth/N ∧
    1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2 = design.grazingSine^2/N ∧
    ∀ t, a.offset t = c.hbar/L * design.offset i * a.P * |a.h (t/L)|
structure PilotPlan (w : Field x) (P : Prior e χ b H) (N : ℕ) (L C : ℝ) where
  disk : Fin 5
  h₀ : ℝ → ℝ
  shape : probeShape h₀
  design : PilotSettings.Design
  K : Fin 6 → ℝ
  separated : ∀ i j, i < j → 2*K i < K j
  arms : Fin 6 → Record → Arm w L
  adaptive : ∀ i r, arms i r = arms i (prefixRecord r i)
  ready : ℝ
  finish : ℝ

  schedule : ∀ r i j, i < j → (arms i r).stop ≤ (arms j r).start
  predict : Fin 6 → Record → P.box
  launch : Fin 6 → Record → Space3 × Space3
  sites : Fin 6 → Record → PilotSite w
  bands : Fin 6 → Annulus
  angularSeparated : Pairwise fun i j => Disjoint (bands i).band (bands j).band
  localizationError : ℝ
  localizationNonneg : 0 ≤ localizationError
  limits : 0 ≤ ready ∧ finish < P.time ∧
    ∀ i r, ready ≤ (arms i r).start ∧ (arms i r).stop ≤ finish ∧
      Window P disk N C (K i) localizationError h₀ design i (arms i r)
        (predict i r) (launch i r) (sites i r) (bands i)
  permit : Fin 6 → Record → Bool
  prefixLaw : ∀ i r, predict i r = predict i (prefixRecord r i) ∧
    launch i r = launch i (prefixRecord r i) ∧ permit i r = permit i (prefixRecord r i)
  sitePrefix : ∀ i r, sites i r = sites i (prefixRecord r i)
  records : Finset Record
  all : ∀ r, r ∈ records ↔ ∀ i,
    if permit i r = true ∧ ∀ j < i, permit j r = true then r i < (arms i r).P else r i = 0
  estimate : Record → P.box
  accept : Record → Bool

variable {C : ℝ} (T : PilotPlan w P N L C)

def PilotPlan.authorized (i : Fin 6) (r : Record) : Prop :=
  T.permit i r = true ∧ ∀ j < i, T.permit j r = true

theorem PilotPlan.authorized_prefix (i : Fin 6) (r : Record) :
    T.authorized i (prefixRecord r i) ↔ T.authorized i r := by
  have gate (j : Fin 6) (hj : j ≤ i) : T.permit j (prefixRecord r i) = T.permit j r := by
    calc
      _ = T.permit j (prefixRecord (prefixRecord r i) j) :=
        (T.prefixLaw j (prefixRecord r i)).2.2
      _ = T.permit j (prefixRecord r j) := by rw [StationPlacement.prefixRecord_nested r hj]
      _ = _ := (T.prefixLaw j r).2.2.symm
  unfold PilotPlan.authorized
  rw [gate i le_rfl]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [gate j hj.le]

theorem PilotPlan.paddedRecord (r : Record) (hr : r ∈ T.records) (i : Fin 6) :
    prefixRecord r i ∈ T.records := by
  apply (T.all _).2
  intro j
  by_cases hj : j < i
  · have arm : T.arms j (prefixRecord r i) = T.arms j r := by
      rw [T.adaptive j (prefixRecord r i), StationPlacement.prefixRecord_nested r hj.le,
        ← T.adaptive j r]
    have gate : T.authorized j (prefixRecord r i) ↔ T.authorized j r := by
      rw [← T.authorized_prefix j (prefixRecord r i), StationPlacement.prefixRecord_nested r hj.le,
        T.authorized_prefix j r]
    simp only [PilotPlan.authorized] at gate
    have outcome : prefixRecord r i j = r j := ite_eq_left hj
    simpa only [gate, arm, outcome] using (T.all r).1 hr j
  · have outcome : prefixRecord r i j = 0 := ite_eq_right hj
    rw [outcome]
    split
    · exact (T.arms j (prefixRecord r i)).levels_positive
    · rfl

def PilotPlan.vetoed (r : Record) : Prop :=
  T.accept r = false ∨ ∃ i, T.permit i r = false

def PilotPlan.stage (i : Fin 6) (r : Record) : Op x.H :=
  let a := T.arms i r
  if T.authorized i r then a.branch (r i) else
    if r i = 0 then unitaryOp (x.wait (L*(a.stop-a.start))) else 0

def PilotPlan.outcome (r : Record) : Op x.H :=
  let u := T.arms
  let last := fun i : Fin 6 => if i.val = 0 then T.ready
    else (u ⟨i.val-1,by omega⟩ r).stop
  unitaryOp (x.wait (L*(T.finish - (u 5 r).stop))) *
    (List.ofFn fun i => T.stage i r *
      unitaryOp (x.wait (L*((u i r).start - last i)))).reverse.prod

def Flight (P : Prior e χ b H) (d : Fin 5) (a : Arm w L) (N : ℕ) (C : ℝ)
    (β : P.box) (site : PilotSite w) :=
  let G := P.D β.val
  let O := P.disks d
  let fits := fun dates K =>
    StationPlacement.fits G P.collar (Set.Ioc 0 G.rim) O (C*b/N) dates (fun _ => K)
  match site with
  | .rim f _ _ => fits (tsupport a.h) (tensorSite f)
  | .grazing _ _ u date E =>
    ∀ b₀ j, fits (bumpDates u (date b₀)) (tensorSite ((E b₀).tensor j))

def PilotPlan.supported (T : PilotPlan w P N L C) (β : P.box) (r : Record) : Prop :=
  ∀ i, T.authorized i r → Flight P T.disk (T.arms i r) N C β (T.sites i r)

def PilotPlan.total : Prop :=
  (∑ r ∈ T.records, (T.outcome r).adjoint * T.outcome r) = 1

def PilotPlan.probability (ρ : State x.H) (r : Record) :=
  (ρ.read ((T.outcome r).adjoint * T.outcome r)).re

def geometricError (θ y : P.box) (p : Four) (js : List Index) : ℝ :=
  let g := (P.D θ.val).g
  let g' := (P.D y.val).g
  let a := (P.D θ.val).field
  let a' := (P.D y.val).field
  |jet4 (a-a') js p| + ∑ i, ∑ j, |jet4 (fun z => g z i j - g' z i j) js p|

def PilotPlan.rms (ρ : State x.H) (f : P.box → ℝ) :=
  Real.sqrt (∑ r ∈ T.records, T.probability ρ r * (f (T.estimate r))^2)

end Stations

end PilotSignals

section Collections
open QG.ScalarModel.Null QG.Canonical.Null Shares
variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Stations.Prior e χ b H}
variable {L C : ℝ} {k : Scale N} {C₅ : Encoder}

namespace Stations
open QG.ScalarModel.Stations

def reserved {m : ℕ} (cell : Fin m → StationPlacement.Cell)
    (t : Record → StationRows.Group k m → ℝ) (σ : ℝ) (T : PilotPlan w P N L C) :=
  b*k.s/(C*(N:ℝ)^3) ≤ 2*σ ∧ 2*σ ≤ C*b*k.s/(N:ℝ)^3 ∧
  (∀ i, (cell i).range ⊆ P.layer.range) ∧
  (∀ i j, i < j → (cell j).upper ≤ (cell i).lower) ∧
  ∀ r ∈ T.records,
    (∀ i, T.finish < t r i - σ ∧ t r i + σ < P.time ∧
      StationPlacement.Window (P.D (T.estimate r).val) (cell i.2.2) (C*b/N) (t r i) σ ∧
      ∃ u ∈ StationPlacement.hits (P.D (T.estimate r).val) (cell i.2.2),
        (P.D (T.estimate r).val).affine u = (cell i.2.2).center ∧
        |t r i - (StationPlacement.date (P.D (T.estimate r).val) u - C*b/(2*N))|
          ≤ C*b*(k.s:ℝ)^2/(N:ℝ)^3) ∧
    (∀ i j, i.2.2 < j.2.2 → t r i + σ ≤ t r j - σ) ∧
    Pairwise (fun i j => 2*σ ≤ |t r i - t r j|)

def rowLeaves (A : Slots P k) (T : PilotPlan w P N L C)
    (cell : Fin A.layout.rows → StationPlacement.Cell) (r : Record) (i : StationRows.Group k A.layout.rows) :=
  ∀ j ∈ A.layout.group i, ∀ u,
    A.rowSample (T.estimate r) j u ∈ patch H (P.D (T.estimate r).val)
      (cell i.2.2).range (P.disks i.2.1)

abbrev RowSources (A : Slots P k) (S : History → Tangent) (T : PilotPlan w P N L C)
    (t : Record → StationRows.Group k A.layout.rows → ℝ) (σ : ℝ) :=
  ∀ r i, {j // j ∈ A.layout.group i} → Bool →
    StationPlacement.CompactAxis (P.D (T.estimate r).val) S L (t r i) σ

def collecting (A : Slots P k) (S : History → Tangent) (T : PilotPlan w P N L C)
    (R : Apparatus x) (ports : Columns R.equipment (StationRows.RegisterIndex A.layout))
    (cell : Fin A.layout.rows → StationPlacement.Cell) (t : Record → StationRows.Group k A.layout.rows → ℝ) (σ : ℝ)
    (sources : RowSources A S T t σ) (ε : ℝ)
    (frame : Record → StationRows.Group k A.layout.rows → OscFrame w A.layout.Ports) (V : Record → StationRows.Group k A.layout.rows → Op R.H) :=
  ∀ r ∈ T.records, ∀ i : StationRows.Group k A.layout.rows,
    rowLeaves A T cell r i ∧
    (∀ j s,
      let D := P.D (T.estimate r).val
      StationPlacement.fits D D.domain (StationPlacement.hits D (cell i.2.2)) (P.disks i.2.1)
        (C*b/N) (Set.Icc (t r i-σ) (t r i+σ)) (sources r i j s).footprint) ∧
    StationSources.corrected (ι := {j // j ∈ A.layout.group i}) b L ε
      (fun j => held S P (T.estimate r) L (t r i) (A.rowSample (T.estimate r) j.1 j.2))
      (fun j => (sources r i j.1 j.2).axis)
      (fun j => if j.2 then (frame r i).p j.1 else (frame r i).q j.1) ∧
    StationRows.exchangeCut A.layout R (frame r i) ports (A.layout.group i) (i.1,some i.2)
      ⌊C*k.cols⌋₊ (V r i)

def rowEnabled {m : ℕ} (T : PilotPlan w P N L C) (t : Record → StationRows.Group k m → ℝ)
    (allow : Record → StationRows.Group k m → Bool) (M : Mask) (r : Record) (i : StationRows.Group k m) : Prop :=
  ¬T.vetoed r ∧ StationPlacement.enabled (fun j i => t r j < t r i)
    (fun j => j.2.1 ∈ M) (fun j => allow r j = true) i

def authorizedSwitch {A : Hilbert} {m : ℕ} (c : Constants) (T : PilotPlan w P N L C)
    (t : Record → StationRows.Group k m → ℝ) (allow : Record → StationRows.Group k m → Bool) (σ : ℝ) (h : ℝ → ℝ)
    (V : Record → StationRows.Group k m → Op A) (M : Mask) (r : Record) (u : ℝ) :=
  ∑ i : StationRows.Group k m, if rowEnabled T t allow M r i then
    envelope c L (t r i) σ h (1+V r i) u else 0

structure Reader (w : Field x) (S : History → Tangent) (A : Slots P k)
    (T : PilotPlan w P N L C) where
  lab : Apparatus x
  ports : Columns lab.equipment (StationRows.RegisterIndex A.layout)
  stock : State lab.equipment
  initial : StationRows.startsReady A.layout lab ports stock
  init : Pull x.H lab.H
  supply : Fresh lab.split stock init
  σ : ℝ
  h : ℝ → ℝ
  pulseLaw : pulse h σ
  cell : Fin A.layout.rows → StationPlacement.Cell
  date : Record → StationRows.Group k A.layout.rows → ℝ
  place : reserved cell date σ T
  allow : Record → StationRows.Group k A.layout.rows → Bool
  frame : Record → StationRows.Group k A.layout.rows → OscFrame w A.layout.Ports
  V : Record → StationRows.Group k A.layout.rows → Op lab.H
  sources : RowSources A S T date σ
  approximationError : ℝ
  setup : collecting A S T lab ports cell date σ sources approximationError frame V
  sharp : Record → StationRows.Group k A.layout.rows → Unitary lab.H lab.H
  sharpAtCentre : ∀ r ∈ T.records, ∀ i, StationFlags.Sharp lab (frame r i) ports (A.layout.group i)
    (i.1,some i.2) (sharp r i)
  quadratic : ∀ r i, StationFlags.Central (w := w) lab
    (returnedGroup w S (P.z (T.estimate r).val) L (date r i) (frame r i) (A.layout.group i))
  returned : ∀ r i, StationFlags.Return lab (frame r i) (A.layout.group i)
    (returnedGroup w S (P.z (T.estimate r).val) L (date r i) (frame r i) (A.layout.group i))
  battery : ∀ i : StationRows.Group k A.layout.rows, StationFlags.Flag lab ports (i.1,some i.2) L
  incomingStock : ∀ i, stock.read ((battery i).split.left.pull
    (StationFlags.pointer (battery i).incoming.vector)) = 1
  programV : Mask → Record → StationRows.Group k A.layout.rows → Op lab.H
  retune : ∀ M r i, StationFlags.ProgramFlip lab ports (battery i) (sharp r i) (V r i) (programV M r i)
  flagIncoming : FlagStock.Incoming ports
  flagStock : ∀ M r, FlagStock.Bank flagIncoming
    (fun i : StationRows.Group k A.layout.rows => (i.1,some i.2)) battery (fun i => (retune M r i).out)
  flagStockStart : ∃ z : flagIncoming.idle.E, ‖z‖ = 1 ∧
    ∀ B, stock.read B = ev (flagIncoming.column 0 z) B
  flagExchange : ∀ M r, r ∈ T.records → ∀ i,
    (flagStock M r).Exchange (frame r i) (A.layout.group i) i ⌊C*k.cols⌋₊
      (retune M r i).sharpMap (programV M r i)
  flagPreserved : ∀ M r, r ∈ T.records → ∀ i (op : Op lab.H),
    op ∈ [unitaryOp (sharp r i), V r i, unitaryOp (retune M r i).tune,
      (retune M r i).sharpMap, programV M r i] →
    FlagStock.PreservesOther battery (fun j => (retune M r j).nominal) i op ∧
    FlagStock.PreservesOther battery (fun j => (retune M r j).out) i op
  U : Mask → Record → ℝ → Unitary lab.H lab.H
  evolve : ∀ M r, r ∈ T.records →
    Evolved lab (authorizedSwitch c T date allow σ h (programV M) M r) (L*T.finish) (L*P.time) (U M r)
  output : Hilbert
  record : Split (Register (↥T.records)) lab.equipment output
  blockRead : Op output → (↥T.records) → Op lab.equipment
  blockSpec : ∀ B r u v, ⟪u, blockRead B r v⟫_ℂ =
    ⟪record.pair (ket r) u, B (record.pair (ket r) v)⟫_ℂ
  collect : Mask → Channel x.H output
  read : ∀ M B, (collect M).pull B = ∑ r : ↥T.records, oneKraus (T.outcome r.val)
    (init (pullOp (U M r.val (L*P.time)) (lab.split.right.pull
      (blockRead B r))))

variable {A : Slots P k} {T : PilotPlan w P N L C} {E : Code k C₅} {θ : P.box}
variable (D : Reader w S A T) (W : Writer w S P A E θ L C)

def Reader.vetoed (M : Mask) (r : Record) : Prop :=
  T.vetoed r ∨ ∃ i, i.2.1 ∈ M ∧ D.allow r i = false

def Reader.vetoFlag (M : Mask) : Op D.output :=
  D.record.left.pull (StationPlacement.recordEffect (fun r : ↥T.records => D.vetoed M r.val))

theorem Reader.vetoFlag_on_record (M : Mask) (r : ↥T.records) (v : D.lab.equipment.E) :
    D.vetoFlag M (D.record.pair (ket r) v) =
      if D.vetoed M r.val then D.record.pair (ket r) v else 0 := by
  rw [Reader.vetoFlag, D.record.first, StationPlacement.recordEffect_apply]
  split
  · rfl
  · apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [D.record.inner]
    simp

theorem Reader.vetoFlag_block (M : Mask) (r : ↥T.records) :
    D.blockRead (D.vetoFlag M) r = if D.vetoed M r.val then 1 else 0 := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [D.blockSpec, D.vetoFlag_on_record]
  by_cases h : D.vetoed M r.val
  · simp [h, D.record.inner, ket]
  · simp [h]

def Reader.rowSupported (β : P.box) (r : Record) (i : StationRows.Group k A.layout.rows) : Prop :=
  StationPlacement.Window (P.D β.val) (D.cell i.2.2) (C*b/N) (D.date r i) D.σ ∧
  ∀ j s, let G := P.D β.val
    StationPlacement.fits G P.collar (StationPlacement.hits G (D.cell i.2.2)) (P.disks i.2.1)
      (C*b/N) (Set.Icc (D.date r i-D.σ) (D.date r i+D.σ)) (D.sources r i j s).footprint

def Reader.badPlacement (β : P.box) (M : Mask) (r : Record) : Prop :=
  D.vetoed M r ∨ ¬T.supported β r ∨
    ∃ i, rowEnabled T D.date D.allow M r i ∧ ¬D.rowSupported β r i

def Reader.placementLoss (β : P.box) (M : Mask) (ρ : State x.H) : ℝ :=
  ∑ r ∈ T.records, if D.badPlacement β M r then T.probability ρ r else 0

def memoryAlgebra (M : Mask) : Algebra D.output :=
  let truncate := fun (a : A.layout.Ports → ℕ) i => if A.layout.inMask M i then a i else 0
  let flags := fun (y : A.layout.Keys → Bool) (j : A.layout.Keys) =>
    if ∃ i ∈ M, ∃ r, j.2 = some (i,r) then y j else true
  generated ((Set.range (fun r : ↥T.records => D.record.left.pull (diag r))) ∪ D.record.right.pull '' {B |
    ∃ F : StationRows.RegisterIndex A.layout → StationRows.RegisterIndex A.layout → ℂ, ∀ a b y z u v,
      ⟪D.ports.V (a,y) u, B (D.ports.V (b,z) v)⟫_ℂ =
        if (∀ i, ¬A.layout.inMask M i → a i = b i) ∧
            (∀ j, (∀ i ∈ M, ∀ r, j.2 ≠ some (i,r)) → y j = z j) then
          F (truncate a,flags y) (truncate b,flags z) * ⟪u,v⟫_ℂ else 0})

def preservedIndicators (M Q : Mask) : Algebra D.output :=
  commutant (memoryAlgebra D Q) ∪
    (Set.range (fun r : ↥T.records => D.record.left.pull (diag r)) ∪
      ({D.vetoFlag M} ∪
        D.record.right.pull '' {X | ∃ j, StationRows.Flag A.layout D.ports j X}))

def ReadDecoder (E : Code k C₅) (M Q : Mask) :=
  StationRows.LocalRead A.layout E D.ports D.record Q
    (memoryAlgebra D Q) (preservedIndicators D M Q)

def TripleDecoders (E : Code k C₅) :=
  ∀ M Q : Mask, T.disk ∈ M → Q ⊆ M → Q.card = 3 → ReadDecoder D E M Q

def atPilot (T : PilotPlan w P N L C) (W : Writer w S P A E θ L C) := W.fieldMap ∘ waitMap x (L*(T.ready-3*W.σ))
def received (M : Mask) := atPilot T W ∘ (D.collect M).pull

def chronBlocks (M : Mask) (B : Op D.output) (Y : Op x.H)
    (O : Op W.lab.equipment) : Op k.Message :=
  W.readAt T.ready (W.lab.split.left.pull
    (∑ r : ↥T.records, oneKraus (T.outcome r.val)
      (D.init (pullOp (D.U M r.val (L*P.time))
        (D.lab.split.left.pull Y * D.lab.split.right.pull (D.blockRead B r))))) *
    W.lab.split.right.pull O)

structure Chronology (M : Mask) where
  environment : Hilbert
  output : Hilbert
  remainder : Split x.H W.lab.equipment environment
  raw : Split D.output environment output
  pull : Pull k.Message output
  actual : StationRows.retained raw remainder pull (chronBlocks D W M)
  memory : ∀ B, pull (raw.left.pull B) = received D W M B

/-- Regroup the same writer field, reader stock and retained writer
register. The regrouping retains correlations with every earlier port. -/
structure PredictedBatteryPath where
  joint : Hilbert
  incoming : Split W.lab.H D.lab.equipment joint
  reader : Split D.lab.H W.lab.equipment joint
  regroup : ∀ v u a, incoming.pair (W.lab.split.pair v u) a =
    reader.pair (D.lab.split.pair v a) u
  stock : D.lab.equipment.E
  stockNorm : ‖stock‖ = 1
  stockRead : ∀ B, D.stock.read B = ev stock B

def PredictedBatteryPath.initial (K : PredictedBatteryPath D W) (v : k.Message.E) : K.joint.E :=
  let start := W.lab.split.pair x.o (W.encoded v)
  let sharp := fun j => pullOp (W.returned j).identify (unitaryOp (W.sharp j))
  let written := (List.ofFn sharp).foldl (fun u F => F u) start
  K.incoming.pair written K.stock

def PredictedBatteryPath.column (K : PredictedBatteryPath D W) (M : Mask) (r : Record)
    (earlier : List (StationRows.Group k A.layout.rows))
    (v : k.Message.E) : K.joint.E :=
  earlier.foldl (fun u j => K.reader.left.pull
    (pullOp (D.returned r j).identify (D.retune M r j).sharpMap) u) (K.initial D W v)

/-- The predicted mean is tested on the complete sharp preceding read in
chronological order using the same enabled sublist as the actual program. -/
def predictedBattery (M : Mask) (r : Record) (i : StationRows.Group k A.layout.rows) : Prop :=
  ∃ K : PredictedBatteryPath D W,
    ∃ earlier : List (StationRows.Group k A.layout.rows),
      earlier.Pairwise (fun j l => D.date r j < D.date r l) ∧
      (∀ j, j ∈ earlier ↔ rowEnabled T D.date D.allow M r j ∧ D.date r j < D.date r i) ∧
      ∃ Q : (D.quadratic r i).Idle K.reader, ∃ μ₀ μ₁ : ℝ,
        (D.battery i).incomingEnergy - (D.retune M r i).out.energy = μ₀-μ₁ ∧
        ∀ v : k.Message.E, ‖v‖ = 1 →
          let u := K.column D W M r earlier v
          let F := D.retune M r i
          K.reader.left.pull (D.lab.split.right.pull ((D.battery i).split.left.pull
            (StationFlags.pointer (D.battery i).incoming.vector))) u = u ∧
          Q.mean u μ₀ ∧ Q.mean (K.reader.left.pull (pullOp (D.returned r i).identify F.sharpMap) u) μ₁

def receiveDrive (M : Mask) (r : Record) : ℝ → Op D.lab.H :=
  authorizedSwitch c T D.date D.allow D.σ D.h (D.programV M) M r

def receivePowerPrefix (M : Mask) (r : Record) (t : ℝ) : Pull k.Message D.lab.H :=
  atPilot T W ∘ oneKraus (T.outcome r) ∘ D.init ∘ pullOp (D.U M r t)

def receivePowerBill (M : Mask) (ρ : State k.Message) (stop : Record → ℝ) : ℝ≥0∞ :=
  ∑ r ∈ T.records, billedWork (receiveDrive D M r) (receivePowerPrefix D W M r)
    ρ (L*T.finish) (L*P.time) (stop r)

def ReceiverCost : Prop :=
  let work := C*c.hbar*(N:ℝ)^4/(L*b)
  let base := stateMean W.field x.D.energy
  MeanBound D.stock D.lab.A work ∧
    (∀ M, T.disk ∈ M →
      (∀ r ∈ T.records, PowerTrace (receiveDrive D M r) (receivePowerPrefix D W M r)
        (L*T.finish) (L*P.time)) ∧
      ∀ ρ stop, receivePowerBill D W M ρ stop ≤ ENNReal.ofReal work) ∧
    ∀ M, T.disk ∈ M → ∀ ρ : State k.Message, ∀ t ∈ Set.Icc (L*T.finish) (L*P.time),
      ∃ σ : Record → State D.lab.H,
        let branch := fun r => receivePowerPrefix D W M r t
        let weight := fun r => (ρ.read (branch r 1)).re
        (∀ r ∈ T.records, ∀ B, ρ.read (branch r B) = weight r • (σ r).read B) ∧
        (∑ r ∈ T.records, weight r *
          |((σ r).read (receiveDrive D M r t)).re|) ≤ work ∧
        ∃ τ, (∀ B, τ.read B = ∑ r ∈ T.records, weight r • (σ r).read B) ∧
          TotalPrice D.lab τ (base + work)

def OnTrial (decode : TripleDecoders D E) (δ : ℝ) :=
  3*W.σ ≤ T.ready ∧ T.total ∧ W.price ∧ ReceiverCost D W ∧
  (∀ M : Mask, T.disk ∈ M → ∀ ρ, ∃ σ, Reduced (atPilot T W) ρ σ ∧
    D.placementLoss θ M σ ≤ δ) ∧
  ∀ M : Mask, ∀ hd : T.disk ∈ M,
    let Φ := received D W M
    (∃ K : Chronology D W M, ∀ Q : Mask, ∀ hs : Q ⊆ M, ∀ hc : Q.card = 3,
      StationRows.decodedTrial A.layout (decode M Q hd hs hc) K.raw K.pull δ) ∧
    (∀ Q : Mask, Q ⊆ M → Q.card ≤ 2 → PrivateAccess Φ (memoryAlgebra D Q) δ) ∧
    (T.disk = 2 → M = threeA ∨ M = threeB →
      restrictedError Φ (received D W five) (memoryAlgebra D M) (C*(N:ℝ)^(-3/2:ℝ)))

/-- The same selected ideal frame, returned from the central mark and
transported to this date in the solved background. -/
def Writer.idealAt (W : Writer w S P A E θ L C) (t : ℝ) (i : k.Ports) (s : Bool) : Amp :=
  dilate L ((S [(P.z θ.val,t)]).direct
    ((S [(P.z θ.val,2*W.σ)]).inverse (dilate L⁻¹ (W.ideal (i,s)))))

def atMarkDisk (t : ℝ) (d : Fin 5) : Algebra x.H :=
  atMark w (P.right θ.val θ.property) S L t (patch H (P.D θ.val) P.layer.range (P.disks d))

def markAlgebra (W : Writer w S P A E θ L C) (t : ℝ) (M : Mask) : Algebra W.lab.H :=
  StationRows.liftAlgebra W.lab.split (patchAt w S P θ L t M)

def MarkAccess (W : Writer w S P A E θ L C) (δ : ℝ) :=
  ∀ t ∈ Set.Icc (3*W.σ) P.time,
    ∃ F : MarkRead.Frame w k L (fun i s => held S P θ L t (A.sample θ i s))
        (atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t),
      (∀ i s, (if s then F.osc.p i else F.osc.q i) =ᵐ[volume] W.idealAt t i s) ∧
      ∀ M : Mask,
        (∀ Q : Mask, Q ⊆ M → Q.card = 3 →
          ∃ D : MarkRead.Read F W.lab E Q (markAlgebra W t Q), MarkRead.Tested D (W.readAt t) δ) ∧
        (3 < M.card → ThreeRecovery (W.readAt t) (markAlgebra W t M) δ) ∧
        (M.card ≤ 2 → PrivateAccess (W.readAt t) (markAlgebra W t M) δ)

end Stations

end Collections

section PilotTests
open QG.ScalarModel.Null QG.Canonical.Null Shares
namespace Stations
open QG.ScalarModel.Stations
variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Prior e χ b H}
variable {L C : ℝ} {k : Scale N} {C₅ : Encoder} {T : PilotPlan w P N L C}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box}

def returnedAxis (S : History → Tangent) (P : Prior e χ b H) (a : Arm w L) (β : Param) (t : ℝ) :=
  (S [(P.z β,t)]).inverse (a.axis t)

def phase (S : History → Tangent) (P : Prior e χ b H) (a : Arm w L) (β : Param) :=
  phaseSample (returnedAxis S P a β) a.h

def rimDenominator (T : PilotPlan w P N L C) (i : Fin 6) (a : Arm w L) :=
  let m := ∫ t in (0:ℝ)..1, (∫ v in (0:ℝ)..t, T.h₀ v)^2
  T.K i*(a.stop-a.start)*m/2

def rim (S : History → Tangent) (T : PilotPlan w P N L C) (i : Fin 6)
    (a : Arm w L) (β : P.box) (ε : ℝ) :=
  let g := returnedAxis S P a β.val
  let Z := faceSlopes (P.D β.val).g b
  let f := if i = 0 then Z.1 else Z.2
  let denom := rimDenominator T i a
  0 < denom ∧ |ScalarModel.Stations.slope g (T.K i) - f| ≤ ε ∧
    |phaseSample g a.h / denom - f| ≤ ε ∧
    impulseBound g a.h (C*(gridScale N)^48)

def phaseRead (T : PilotPlan w P N L C) (r : Record) (i : Fin 6) :=
  cis (2*Real.pi*r i/(T.arms i r).P)

def fit (S : History → Tangent) (T : PilotPlan w P N L C) (r : Record)
    (i j : Fin 6) (β : Param) :=
  let dist := fun l =>
    let a := T.arms l r
    let chord := ‖phaseRead T r l - cis (-phase S P a β)‖
    if l.val < 2 then chord / rimDenominator T l a else chord
  dist i ^ 2 + dist j ^ 2

open StationSources

def returnedBand (S : History → Tangent) (T : PilotPlan w P N L C) (i : Fin 6)
    (r : Record) (β : P.box) : Prop :=
  let A := T.bands i
  let ε := T.localizationError
  let returnAt := fun t a => (S [(P.z β.val,t)]).inverse a
  match T.sites i r with
  | .rim _ _ _ =>
    ∀ t ∈ tsupport (T.arms i r).h, angularTail H ε A (returnedAxis S P (T.arms i r) β.val t)
  | .grazing _ _ u date E =>
    ∀ b₀ t, t ∈ bumpDates u (date b₀) →
      angularTail H ε A (returnedAxis S P (T.arms i r) β.val t) ∧
      ∀ j, angularTail H ε A (returnAt t ((E b₀).q (T.K i) j)) ∧
        angularTail H ε A (returnAt t ((E b₀).p (T.K i) j))

/-- Both endpoint forces are compressed from one input propagated on the
same predicted geometry. The number cut uses these actual endpoint axes. -/
def pairedFlight (S : History → Tangent) (T : PilotPlan w P N L C)
    (i : Fin 6) (r : Record) : Prop :=
  match T.sites i r with
  | .rim _ _ _ => True
  | .grazing _ _ u date frame =>
    ∃ f : Amp, Amplitude f ∧ normAmp f ≤ C ∧
      ∀ endpoint t, t ∈ bumpDates u (date endpoint) →
        let F := frame endpoint
        let q := F.q (T.K i)
        let p := F.p (T.K i)
        let flight := (S [(P.z (T.predict i r).val,t)]).direct f
        F.coefficients t = PilotSettings.coordinates q p flight

def Calibrated (S : History → Tangent) (T : PilotPlan w P N L C) (ε : ℝ) :=
  ∃ grid : Finset (↥P.box), ∃ y : Fin 3 → Record → P.box,
    (∀ β : P.box, ∃ u ∈ grid, ‖u.val-β.val‖ ≤ (N:ℝ)^(-5:ℤ)) ∧
    (∀ i r, (T.authorized i r →
        Flight P T.disk (T.arms i r) N C (T.predict i r) (T.sites i r)) ∧
      pairedFlight S T i r ∧ (∀ β : P.box, returnedBand S T i r β) ∧
      (T.arms i r).sample = (T.arms i 0).sample ∧
      (i.val < 2 → ∀ β, rim S T i (T.arms i r) β ε)) ∧
    ∀ r ∈ T.records, T.estimate r = y 2 r ∧ ∀ l : Fin 3,
      let i : Fin 6 := ⟨2*l.val,by omega⟩
      let j : Fin 6 := ⟨2*l.val+1,by omega⟩
      let a := fun β => (phase S P (T.arms i r) β, phase S P (T.arms j r) β)
      let inside := fun β : ↥P.box =>
        l.val = 0 ∨ ‖β.val - (T.predict i r).val‖ ≤ 1/(C*T.K i)
      (l.val > 0 → T.predict i r = y ⟨l.val-1,by omega⟩ (prefixRecord r i) ∧
        T.predict j r = T.predict i r) ∧
      (∀ β : P.box, inside β → DifferentiableAt ℝ a β.val ∧
        (fderiv ℝ a β.val).ker = ⊥) ∧
      (T.authorized j r → y l r ∈ grid ∧ inside (y l r) ∧ ∀ u ∈ grid, inside u →
        fit S T r i j (y l r).val ≤ fit S T r i j u.val + (N:ℝ)^(-10:ℤ))

def PilotPlan.prior (T : PilotPlan w P N L C) (r : Record) (i : Fin 6) :=
  let u := T.arms
  let last := fun j : Fin 6 => if j.val = 0 then T.ready else (u ⟨j.val-1,by omega⟩ r).stop
  unitaryOp (x.wait (L*((u i r).start-last i))) *
    (List.ofFn fun j => if j < i then T.stage j r *
      unitaryOp (x.wait (L*((u j r).start-last j))) else 1).reverse.prod

def pilotPowerPrefix (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    (j : Fin (T.arms i r).P) (t : ℝ) : Pull x.H x.H :=
  oneKraus (T.prior r i) ∘
    pullOp (if T.authorized i r then (T.arms i r).U j t
      else x.wait (t-L*(T.arms i r).start))

def pilotDrive (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    (j : Fin (T.arms i r).P) : ℝ → Op x.H :=
  if T.authorized i r then (T.arms i r).H j else 0

def pilotPowerBill (T : PilotPlan w P N L C) (ρ : State x.H)
    (stop : Fin 6 → Record → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin 6, ∑ r ∈ T.records.image (fun r => prefixRecord r i),
    let arm := T.arms i r
    ∑ j : Fin arm.P, ENNReal.ofReal (arm.weights j ^ 2) *
      billedWork (pilotDrive T i r j) (pilotPowerPrefix T i r j) ρ (L*arm.start) (L*arm.stop) (stop i r)

def PilotPrice (T : PilotPlan w P N L C) (ρ : State x.H) (base : ℝ) :=
  let B := C*c.hbar*(N:ℝ)^4/(L*b)
  (∀ i, ∀ r ∈ T.records.image (fun r => prefixRecord r i),
    let arm := T.arms i r
    ∀ j : Fin arm.P,
      PowerTrace (pilotDrive T i r j) (pilotPowerPrefix T i r j) (L*arm.start) (L*arm.stop)) ∧
  (∀ stop, pilotPowerBill T ρ stop ≤ ENNReal.ofReal B) ∧
  ∀ i, ∀ u ∈ Set.Icc (0:ℝ) 1,
    let records := T.records.image (fun r => prefixRecord r i)
    let arm := T.arms i
    let t := fun r => L*((1-u)*(arm r).start+u*(arm r).stop)
    let cost := fun r j => pilotPowerPrefix T i r j (t r) (pilotDrive T i r j (t r))
    (∑ r ∈ records, ∑ j, (arm r).weights j ^ 2 * (ρ.read (cost r j)).re) ≤ B ∧
    ∃ σ : State x.H, MeanBound σ x.D.energy (base+B) ∧
      ∀ A, σ.read A = ∑ r ∈ records, ∑ j, (arm r).weights j ^ 2 •
        ρ.read (pilotPowerPrefix T i r j (t r) A)

end Stations

end PilotTests

section Boundary
open QG.ScalarModel.Null QG.Canonical.Null Shares
namespace Stations
open QG.ScalarModel.Stations
variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Prior e χ b H}
variable {L C : ℝ} {k : Scale N} {C₅ : Encoder} {T : PilotPlan w P N L C}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box}

def instrumentCost (D : Reader w S A T) (W : Writer w S P A E θ L C) : Prop :=
  let B := C*(N:ℝ)^3
  SpaceBudget W.ports B ∧ SpaceBudget (W.written ∘ W.lab.split.right.pull) B ∧
    log2 T.records.card ≤ B ∧ ∀ M, T.disk ∈ M →
      SpaceBudget (received D W M) B

/-- One finite support across the box and all register inputs. -/
def reachedSpace {G : Hilbert} (Φ : P.box → Pull k.Message G) (bits : ℝ) : Prop :=
  ∃ n : ℕ, log2 n ≤ bits ∧ 0 < n ∧
    ∃ V : Iso (Dits n) G, ∀ β, Φ β (projector V) = 1

/-- Before any choice of a surviving triple, read the entire equipment
and its public record at an arbitrary powered or free prefix. -/
def receivedAt (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (M : Mask) (t : ℝ) : Pull k.Message D.output :=
  fun B => atPilot T W (∑ r : ↥T.records, oneKraus (T.outcome r.val)
    (D.init (pullOp (D.U M r.val t) (D.lab.split.right.pull (D.blockRead B r)))))

theorem receivedAt_final (D : Reader w S A T) (W : Writer w S P A E θ L C) (M : Mask) :
    receivedAt D W M (L*P.time) = received D W M := by
  funext B
  exact congrArg (atPilot T W) (D.read M B).symm

def writingSpace (W : Writer w S P A E θ L C) (bits : ℝ) : Prop :=
  ∃ n : ℕ, log2 n ≤ bits ∧ 0 < n ∧ ∃ V : Iso (Dits n) W.lab.equipment,
    W.ports (projector V) = 1 ∧
    (∀ t ∈ Set.Icc 0 (3*L*W.σ),
      W.powerPrefix t (W.lab.split.right.pull (projector V)) = 1) ∧
    ∀ t ∈ Set.Icc (3*W.σ) P.time,
      W.readAt t (W.lab.split.right.pull (projector V)) = 1

/-- Coherent phase indices together with all reachable public prefixes,
including histories that have already refused a pulse. -/
def pilotSpace (T : PilotPlan w P N L C) (bits : ℝ) : Prop :=
  ∀ i, log2 (∑ r ∈ T.records.image (fun r => prefixRecord r i), (T.arms i r).P) ≤ bits

structure Installation (w : Field x) (S : History → Tangent)
    (P : Prior e χ b H) (k : Scale N) (E : Code k C₅) (L C : ℝ) where
  ports : Slots P k
  rowBound : (ports.layout.rows : ℝ) ≤ C*N
  axes : ∀ β, boundedAxes k b C fun i s =>
    (P.right β.val β.property).f (ports.sample β i s)
  write : ∀ β, Writer w S P ports E β L C
  pilot : Fin 5 → PilotPlan w P N L C
  plate : ∀ d, (pilot d).disk = d
  dataBand : StationSources.Annulus
  dataDegrees : N/C ≤ (dataBand.low : ℝ) ∧ (dataBand.high : ℝ) ≤ C*N
  pilotApart : ∀ d i, Disjoint dataBand.band ((pilot d).bands i).band
  dataTail : ∀ β i,
    let W := write β
    let G := (S [(P.z β.val,2*W.σ)]).inverse
    StationSources.angularTail H W.approximationError dataBand (G (dilate L⁻¹ (W.T.q i))) ∧
    StationSources.angularTail H W.approximationError dataBand (G (dilate L⁻¹ (W.T.p i)))
  get : ∀ d, Reader w S ports (pilot d)
  batteryCalibration : ∀ d M r, r ∈ (pilot d).records → ∀ i,
    rowEnabled (pilot d) (get d).date (get d).allow M r i →
    predictedBattery (get d) (write ((pilot d).estimate r)) M r i
  decode : ∀ d, TripleDecoders (get d) E
  writerFlagPrefixes : ∀ β,
    let W := write β
    let Q := W.lab.split.right.pull W.flagStock.projection
    (∀ t ∈ Set.Icc 0 (3*L*W.σ), W.powerPrefix t Q = 1) ∧
    ∀ t ∈ Set.Icc (3*W.σ) P.time, W.readAt t Q = 1
  receiverFlagPrefixes : ∀ d β M r, r ∈ (pilot d).records →
    ∀ t ∈ Set.Icc (L*(pilot d).finish) (L*P.time),
      let D := get d
      let branch := receivePowerPrefix D (write β) M r t
      branch (D.lab.split.right.pull (D.flagStock M r).projection) = branch 1
  writerSpace : ∀ β, writingSpace (write β) (C*(N:ℝ)^3)
  phaseSpace : ∀ d, pilotSpace (pilot d) (C*(N:ℝ)^3)
  receiverSpace : ∀ d, ∃ n : ℕ, log2 n ≤ C*(N:ℝ)^3 ∧ 0 < n ∧
    ∃ V : Iso (Dits n) (get d).output, ∀ β M, (pilot d).disk ∈ M →
      ∀ t ∈ Set.Icc (L*(pilot d).finish) (L*P.time),
        receivedAt (get d) (write β) M t (projector V) = 1
  workspace : ∀ d M Q hd hs hc,
    let R := decode d M Q hd hs hc
    let bits := C*(N:ℝ)^3
    let collect := fun β => received (get d) (write β) M
    let aligned := fun β => collect β ∘ oneKraus ((get d).record.right.pull (unitaryOp R.undo))
    let finish := fun β => collect β ∘ R.run ports.layout
    reachedSpace (P := P) (k := k) aligned bits ∧
    reachedSpace (P := P) (k := k) (fun β => aligned β ∘ isometry R.checked.read) bits ∧
    reachedSpace (P := P) (k := k) finish bits ∧
    reachedSpace (P := P) (k := k) (fun β => finish β ∘ R.checked.split.right.pull) bits

def Sound (U : Installation w S P k E L C) (δ : ℝ) :=
  ∀ β : P.box, let W := U.write β
               MarkAccess W δ ∧ ∀ d, OnTrial (U.get d) W (U.decode d) δ ∧
                instrumentCost (U.get d) W ∧
                ∀ ρ, ∃ σ, Reduced (atPilot (U.pilot d) W) ρ σ ∧
                  PilotPrice (U.pilot d) σ (stateMean W.field x.D.energy)

structure Network (w : Field x) (S : History → Tangent) (P : Prior e χ b H) where
  C : ℝ
  N : ℕ → ℕ
  k : (n : ℕ) → Scale (N n)
  C₅ : Encoder
  fiveSites : FiveCode C₅
  large : 1 ≤ C ∧ Tendsto N atTop atTop ∧ Tendsto (fun n => (k n).s) atTop atTop
  count : ∀ n, Adequate (k n) C ∧ (N n:ℝ)^3/C ≤ (k n).qubits ∧ (k n).qubits ≤ C*(N n:ℝ)^3
  level : ∀ n, (k n).level = (k 0).level
  E : ∀ n, Code (k n) C₅
  scale : ℕ → ℝ
  threshold : ∀ n, 0 < scale n
  system : ∀ n L, scale n ≤ L → Installation w S P (k n) (E n) L C
  δ : ℕ → ℝ
  errors : rapid atTop (fun n => N n) δ ∧ ∀ n, 0 ≤ δ n
  approximations : ∀ᶠ n in atTop, ∀ L h,
    let A := system n L h
    (∀ β, (A.write β).approximationError ≤ δ n) ∧
      ∀ d, (A.get d).approximationError ≤ δ n ∧ (A.pilot d).localizationError ≤ δ n
  delivery : ∀ᶠ n in atTop, ∀ L h, Sound (system n L h) (δ n)

def AtFace {z : Label} {D : Diamond e b z} {t : Bool}
    (w : Field x) (S : History → Tangent) (J : Inverse H D t C) :=
  Equivalence w J S ∧ PatchCommutation w J S ∧
    ∀ K, IsCompact K → K ⊆ D.slab → ∀ t ∈ K, ∃ (R p : ℝ → ℝ → ℝ),
      ∀ r ∈ Set.Icc (b/7) (b/6), p 0 r = 1 ∧ movingRadius D.g R p t r

def BothFaces (w : Field x) (S : History → Tangent) (P : Prior e χ b H) :=
  (∃ D : Diamond e b 0, ∃ J : Inverse H D false P.C, AtFace w S J) ∧
  (∀ β : P.box, AtFace w S (P.right β.val β.property)) ∧
    ∃ ε > (0:ℝ), ∀ u ∈ P.layer.range, ∀ β : P.box,
      let D := P.D β.val
      let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) u
      let a := D.q (0,r)
      ε ≤ |a.2 + a.1 - b|

end Stations
open Stations in
def Boundary {c : Constants} {x : Realized c} (w : Field x) (e : Background x) (S : History → Tangent) : Prop :=
  ∃ H : Harmonics, ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ P : Prior e χ b H,
      P.center = (Real.pi*c.G*η^2,a) ∧ BothFaces w S P ∧ Nonempty (Network w S P)

end Boundary

section Pilot
open QG.ScalarModel.Null QG.Canonical.Null Shares
namespace Stations
open QG.ScalarModel.Stations
variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Prior e χ b H}
variable {L C : ℝ} {k : Scale N} {C₅ : Encoder} {T : PilotPlan w P N L C}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box}

def interiorCompact (P : Prior e χ b H) (K : Set Four) :=
  IsCompact K ∧ ∃ u > (0:ℝ), ∀ β : P.box, Metric.thickening u K ⊆ (P.D β.val).domain

def marks (P : Prior e χ b H) (β : P.box) (v : ℝ) :=
  let D := P.D β.val
  let r := Function.invFunOn D.affine (Set.Icc 0 D.rim) (v*D.B)
  (D.B,r,4*Real.pi*r^2,D.q (0,r))

def fitsInterior (T : PilotPlan w P N L C) (ρ : State x.H)
    (β : P.box) (K : Set Four) (n : ℕ) (B : ℝ) :=
  ∃ E : P.box → ℝ, T.rms ρ E ≤ B ∧
    ∀ y : P.box, (∀ p ∈ K, ∀ js : List Index, js.length ≤ n → geometricError β y p js ≤ E y) ∧
      ∀ v ∈ Set.Icc (0:ℝ) 1, ‖marks P y v - marks P β v‖ ≤ E y

def Accuracy (T : PilotPlan w P N L C) (β : P.box) (ρ : State x.H) :=
  let u := (N:ℝ)^(-4:ℤ)
  T.rms ρ (fun y => ‖y.val-β.val‖) ≤ C*u ∧
  (∀ G, c.G/2 ≤ G → |G-c.G| ≤ u →
    T.rms ρ (fun y => y.val.1/(Real.pi*G) - β.val.1/(Real.pi*c.G)) ≤ C*u)

def Survey (U : Network w S P) :=
  (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ (h : ℝ → ℝ) (m : Fin 6 → ℝ → ℝ) (K : Fin 6 → ℝ) (design : PilotSettings.Design),
      ∀ᶠ n in atTop, ∀ L l d,
        let A := U.system n L l
        let T := A.pilot d
        T.h₀ = h ∧ T.design = design ∧ Calibrated S T (ε n) ∧ (∀ i, T.K i = K i * frequency (U.N n) i ∧
          (T.arms i 0).sample = m i) ∧
        ∀ β ρ, ∃ σ, Reduced (atPilot T ((U.system n L l).write β)) ρ σ ∧
          Accuracy T β σ ∧
          ∀ M, T.disk ∈ M → (A.get d).placementLoss β M σ ≤ U.δ n) ∧
  ∀ K, interiorCompact P K → ∀ j, ∃ B > (0:ℝ), ∀ᶠ n in atTop, ∀ L l d β ρ,
    let T := (U.system n L l).pilot d
    ∃ σ, Reduced (atPilot T ((U.system n L l).write β)) ρ σ ∧
      fitsInterior T σ β K j (B*(U.N n:ℝ)^(-4:ℤ))

end Stations
open Stations
variable {c : Constants} {x : Realized c}

def Pilot (w : Field x) (e : Background x) (S : History → Tangent) :=
  ∃ H : Harmonics, ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ P : Prior e χ b H,
      P.center = (Real.pi*c.G*η^2,a) ∧ BothFaces w S P ∧ ∃ U : Network w S P, Survey U

theorem Pilot.boundary {w : Field x} {e : Background x} {S : History → Tangent}
    (h : Pilot w e S) : Boundary w e S := by
  obtain ⟨H, box⟩ := h
  refine ⟨H, fun χ hχ => (box χ hχ).mono ?_⟩
  intro a ha
  exact ha.mono fun _ hb => hb.mono fun _ ⟨P, c₀, faces, U, _⟩ => ⟨P, c₀, faces, ⟨U⟩⟩

end Pilot

end QG.Canonical
