import QG.Canonical.BlackHoles.Capture
import QG.ScalarModel.BlackHoles.LabelLaw
import QG.Canonical.BlackHoles.HeldRead

/-! The label instrument uses the preconversion annulus flags, with the median taken on the
indicated factor. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Classical

namespace QG.Canonical.IncidentCalibration
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F}

def lowerCentre {n : ℕ} (σ : Spins n) (heads : Fin n → Bool)
    (y : Shell n) (Q : Mat3) (X : Space3) : Prop :=
  let sample := Finset.univ.filter (fun j => σ j = sc ∧ heads j)
  let taken := if sample = ∅ then Finset.univ else sample
  ∀ j,
    let rank := (taken.card+1)/2
    (taken.filter (fun k => Q.mulVec (y k) j < Q.mulVec X j)).card < rank ∧
      rank ≤ (taken.filter (fun k => Q.mulVec (y k) j ≤ Q.mulVec X j)).card

def recentered {n : ℕ} (C : Front.Centre) (σ : Spins n) (heads : Fin n → Bool)
    (y : Shell n) (Q : Mat3) : Mat3 × Space3 × Shell n :=
  let X := C n σ heads y Q
  (Q, X, fun k => y k-X)

theorem recentered_recover {n : ℕ} (C : Front.Centre) (σ : Spins n)
    (heads : Fin n → Bool) (y : Shell n) (Q : Mat3) (j : Fin n) :
    (recentered C σ heads y Q).2.2 j + (recentered C σ heads y Q).2.1 = y j := by
  exact sub_add_cancel _ _

def annularPart (c : Constants) (e : ℝ) (g : Amp) : Amp :=
  fun k => if frequency c k ∈ Set.Ioo e (2*e) then g k else 0

/-- The two factors of the original annulus split are taken before
conversion. The coherent columns specify this split on the full Fock space. -/
structure AnnularSplit (a : QG.Canonical.BH.Inputs B) where
  rest : Hilbert
  annular : Hilbert
  split : Split rest annular x.H
  intoRest : Iso rest x.H
  intoAnnular : Iso annular x.H
  restSupport : ∀ v, annulusEmpty x a.e (intoRest v)
  annularSupport : ∀ v n, ∀ᵐ k ∂volume,
    (∃ j : Fin n, frequency c (k j) ∉ Set.Ioo a.e (2*a.e)) → x.F.wave n (intoAnnular v) k = 0
  restVacuum : rest.E
  annularVacuum : annular.E
  restEmpty : intoRest restVacuum = x.F.o
  annularEmpty : intoAnnular annularVacuum = x.F.o
  factors : ∀ g, Amplitude g →
    x.F.expVec g = split.pair
      (intoRest.toContinuousLinearMap.adjoint (x.F.expVec (g-annularPart c a.e g)))
      (intoAnnular.toContinuousLinearMap.adjoint (x.F.expVec (annularPart c a.e g)))
  vacuumProjection : ∀ u v, a.read.vac (split.pair u v) =
    ⟪annularVacuum,v⟫_ℂ • split.pair u annularVacuum
  restSection : annular.E → Between x.H rest
  annularSection : rest.E → Between x.H annular
  restInner : ∀ u v z, ⟪u,restSection v z⟫_ℂ = ⟪split.pair u v,z⟫_ℂ
  annularInner : ∀ u v z, ⟪v,annularSection u z⟫_ℂ = ⟪split.pair u v,z⟫_ℂ
  annularBasis : HilbertBasis ℕ ℂ annular.E

def AnnularSplit.fallback {a : QG.Canonical.BH.Inputs B} (A : AnnularSplit a) (X : Space3)
    (v : x.H.E) : (a.conversion X).ports.E × A.annular.E :=
  ((a.conversion X).analyse x.o, A.annularSection A.restVacuum v)

theorem AnnularSplit.fallbackVacuum {a : QG.Canonical.BH.Inputs B} (A : AnnularSplit a)
    (X : Space3) (v : x.H.E) (j : Fin 4) (O : Op x.H) :
    ev (A.fallback X v).1 (((a.conversion X).output j).pull O) = ev x.o O :=
  (a.conversion X).vacuum j O

abbrev PositionRecord (n : ℕ) := Spins n × (Fin n → Bool) × Mat3 × Space3 × Shell n

/-- The ordinary position Fourier coordinates retain the frame, spin,
sampling choices and every relative position at the recorded centre. -/
def medianRecordMass (a : QG.Canonical.BH.Inputs B) (v : x.H.E)
    (S : ∀ n, Set (PositionRecord n)) (m : ℝ) : Prop :=
  ∃ z : ∀ n, Spins n → Shell n → ℂ,
    (∀ n σ, QG.ScalarModel.BH.IdleLaw.positionWave c (fun k => x.F.wave n v k σ) (z n σ)) ∧
    HasSum (fun j =>
      let n := j+1
      ∑ σ : Spins n, ∑ h : Fin n → Bool,
        (∫ Q, ∫ y, if (σ,h,recentered a.centre σ h y Q) ∈ S n then ‖z n σ y‖^2 else 0
          ∂volume ∂a.rotations)/(2:ℝ)^n) m

def centres (S : Set Space3) (n : ℕ) : Set (PositionRecord n) :=
  {p | p.2.2.2.1 ∈ S}

/-- The selected median integral of ClockChart. -/
def medianMass (a : QG.Canonical.BH.Inputs B) (v : x.H.E) (S : Set Space3) (m : ℝ) : Prop :=
  medianRecordMass a v (centres S) m

/-- The first flag records a nonempty complement. On its failure the
same position rule acts on the annular factor, before supplying a fresh
incident vacuum. The simultaneous vacuum has its own zero coefficient. -/
def conditionalRecords {a : QG.Canonical.BH.Inputs B} (A : AnnularSplit a)
    (v : x.H.E) (S : ∀ n, Set (PositionRecord n)) (m : ℝ) : Bool → Bool → Prop
  | true, true => medianRecordMass a (a.read.vac v) S m
  | true, false =>
      ∃ μ : ℕ → ℝ, HasSum μ m ∧ ∀ k,
        medianRecordMass a (A.intoRest (A.restSection (A.annularBasis k) (v-a.read.vac v))) S (μ k)
  | false, false => medianRecordMass a (A.intoAnnular (A.annularSection A.restVacuum v)) S m
  | false, true => m = 0

def conditionalMass {a : QG.Canonical.BH.Inputs B} (A : AnnularSplit a)
    (v : x.H.E) (S : Set Space3) (m : ℝ) :=
  conditionalRecords A v (centres S) m

/-- The centre uses the scalar heads whenever any are present.
This event is distinct from occupation of the whole complement. -/
def sampleAt (S : Set Space3) (sample : Bool) (n : ℕ) : Set (PositionRecord n) :=
  {p | p.2.2.2.1 ∈ S ∧ decide (∃ i, p.1 i = sc ∧ p.2.1 i = true) = sample}

/-- Only the complement bit is a permanent flag. The vacuum question
is asked inside the converted incident fibre. On fallback the nonempty
annular system has already supplied the position on the left. -/
def classified (a : QG.Canonical.BH.Inputs B) (live vacant : Bool) : Op x.H :=
  let V := a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o)
  if live then (if vacant then V else 1-V) else (if vacant then 0 else 1)

/-- The original source before propagation. The first partition labels
are discrete. The two position laws use the same split and the same
coefficient as the completed analysis. -/
structure SpatialFlags {a : QG.Canonical.BH.Inputs B} (A : AnnularSplit a) : Prop where
  resolves : ∀ R j, B.clock.s.floor ≤ j → ∀ b z, b ∈ Aperture.massRange j →
    (∃ k : ℤ, b = k*weight B.clock.s j ∧ 0 < b) →
    (∃ k : ℕ, z = k*B.clock.s.ζ j ∧ z ≤ 1/8) →
    ∀ v, ⟪x.o,v⟫_ℂ = 0 →
      let μ := (a.released.placement R).labelMeasure.prod (volume : Measure Space3)
      let y := a.released.spatial.full j b z v
      MemLp y 2 μ ∧
      (∀ᵐ p ∂μ, y p ≠ 0 → p.1.1.1 = j ∧ total p.1.1 = b ∧ p.1.1.2.2.1 = z ∧
        p.1.1.2.2.2.2.2.2 = p.1.1.2.2.2.2.2.1) ∧
      (∀ᵐ p ∂μ, p.1.1.2.2.2.2.2.1 = false →
        a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o) (y p) = y p) ∧
      ∀ S : Set Space3, MeasurableSet S → ∀ live vacant sample,
        conditionalRecords A v (sampleAt S sample)
          (∫ p in {p | p.2 ∈ S ∧ p.1.1.2.2.2.2.2.1 = live ∧ p.1.2.1 = sample},
            ‖classified a live vacant (y p)‖^2 ∂μ) live vacant

def cell (j : ℕ) (b z : ℝ) (E : Set ℝ) (S : Set Space3)
    (nonempty empty : Bool) : Set Tag :=
  {l | l.2.2.2.2.2 = (nonempty,empty) ∧ l.1 = j ∧ total l = b ∧ l.2.2.1 = z ∧
    shift l ∈ E ∧ centre l ∈ S}

def aboveDelay (s : Schedule) (j : ℕ) : Set ℝ :=
  {u | 3*Δ s j < clockSpeed s j*u}

def fineAt (t u : ℝ) (p : Front.Fine × Space3) : Front.Fine :=
  (ReleasedColumn.atAge p.1 t u p.2, p.1.2)

def minimumGain (s : Schedule) (R : ℝ) :=
  sInf (gain s '' {j | active R j})

/-- The base label records the nonempty complement. The incident
vacuum bit is a spectral test within its fibre. -/
def flagged (l : Tag) (empty : Bool) : Tag :=
  (l.1,total l,l.2.2.1,shift l,centre l,l.2.2.2.2.2.1,empty)

def selectFibre (a : QG.Canonical.BH.Inputs B) (D : Set Tag) (l : Tag) (v : x.H.E) :=
  if l.2.2.2.2.2.1 then
    (if flagged l true ∈ D then a.read.vac v else 0) +
    (if flagged l false ∈ D then v-a.read.vac v else 0)
  else if flagged l false ∈ D then v else 0

/-- The complete return uses one decoder for the bare and perturbed
inputs. A Weyl acts before the vacuum test on both incident sectors.
The empty complement and the defect retain their own coordinates. -/
structure TerminalDecoder (a : QG.Canonical.BH.Inputs B) where
  carrier : Hilbert
  decode : ℝ → ℝ → Iso x.H carrier
  measure : Measure Tag
  coefficients : ReleasedColumn.Coefficients (x := x) carrier Tag measure
  original : Op carrier
  originalProjection : IsSelfAdjoint original ∧ original*original = original
  labels : Spectral carrier Tag
  compatible : ∀ D, MeasurableSet D → Commute original (labels.P D)
  flagTest : ∀ D, MeasurableSet D → ∀ v,
    coefficients.read (labels.P D (original v)) =ᵐ[measure] fun l =>
      selectFibre a D l (coefficients.read (original v) l)
  weights : ∀ R t v, B.Y.μ t v = labels.law (original (decode R t v))
  fallback : ∀ v, ∀ᵐ l ∂measure, l.2.2.2.2.2.1 = false →
    let u := coefficients.read (original v) l
    a.read.vac u = u
  displacement : Amp → Unitary carrier carrier
  onOriginal : ∀ g, Amplitude g → annularPart c a.e g =ᵐ[volume] g → ∀ v,
    coefficients.read (displacement g (original v)) =ᵐ[measure] fun l =>
      let u := coefficients.read (original v) l
      if l.2.2.2.2.2.1 then x.F.D g u else u
  converted : ∀ g, Amplitude g → annularPart c a.e g =ᵐ[volume] g → ∀ X u,
    let W := a.conversion X
    W.analyse (x.F.D g u) = (List.ofFn fun j : Fin 4 => (W.output j).pull
      (unitaryOp (x.F.D (convert c a.e X j g)))).prod (W.analyse u)
  vacancy : ∀ g, Amplitude g → annularPart c a.e g =ᵐ[volume] g →
    ∀ v, a.read.vac v = v →
      a.read.vac (x.F.D g v) = (Real.exp (-(normAmp g)^2/2) : ℂ) • v
  onDefect : ∀ g v, displacement g (v-original v) = v-original v
  apparatus : Hilbert
  split : Split x.H apparatus carrier
  blank : apparatus.E
  normalized : ‖blank‖ = 1
  rotation : ℝ → ℝ → ℝ → Unitary carrier carrier
  path : ∀ R t v, rotation R t 0 v = v ∧ Continuous (fun s => rotation R t s v)
  returned : ∀ R t v, rotation R t 1 (split.pair v blank) = decode R t v
  price : ∃ C > (0:ℝ), ∀ i, ∀ᶠ R in atTop,
    ∀ t ∈ Set.Icc (QG.Canonical.BH.startTime B R) (120*R^3),
    ∀ v ∈ ({QG.Canonical.BH.actual B.pair w i R t, elapsed x t x.o} : Set x.H.E),
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ σ : State x.H,
      (∀ A, σ.read A = ev (rotation R t s (split.pair v blank)) (split.left.pull A)) ∧
        MeanBound σ x.D.energy (C*R*c.mass)
  inserted : ∀ i (C η : ℝ), 0 < C → 0 < η → ∀ᶠ R in atTop,
    ∀ t ∈ Set.Icc (QG.Canonical.BH.startTime B R) (120*R^3),
    ∀ g, Amplitude g → annularPart c a.e g =ᵐ[volume] g → normAmp g ≤ C →
      let v := QG.Canonical.BH.pulse B.pair w i R
      let moved := elapsed x t (x.J (x.F.D g (x.J.symm v)))
      ‖decode R t moved -
        displacement g (decode R t (QG.Canonical.BH.actual B.pair w i R t))‖ ≤
        (minimumGain B.clock.s R)^(-1+η)

namespace TerminalDecoder

open ReleasedColumn
variable {a : QG.Canonical.BH.Inputs B} (T : TerminalDecoder a)

/-- The nonempty complement before inspecting its incident occupation. -/
def live (v : T.carrier.E) :=
  T.labels.P {l | l.2.2.2.2.2.1 = true} (T.original v)

def labelAt (t : ℝ) (p : ReleaseIndex) : Tag :=
  atAge p.1 t p.2.1 p.2.2

def fibreTest (a : QG.Canonical.BH.Inputs B) (l : Tag) (D : Set Tag) : Op x.H :=
  (if flagged l true ∈ D then classified a l.2.2.2.2.2.1 true else 0) +
  (if flagged l false ∈ D then classified a l.2.2.2.2.2.1 false else 0)

abbrev sectionMeasure (a : QG.Canonical.BH.Inputs B) (R : ℝ) : Measure ReleaseIndex :=
  (a.released.placement R).labelMeasure.prod volume

/-- Resolve the entire returned original branch in the *input* coordinates of
the physical release. Its left multiplicity is the same residual field,
and its right coordinate carries the whole incident arm. -/
structure ReturnChart (R t : ℝ) where
  pre : T.carrier.E →L[ℂ] Lp x.H.E 2 (sectionMeasure a R)
  restrict : ∀ v, pre (T.original v) = pre v
  resolution : ∀ v, pre (T.decode R t v) =ᵐ[sectionMeasure a R] fun p =>
    let j := p.1.1.1
    if hj : B.clock.s.floor ≤ j then
      if p.2.1 ∈ aboveDelay B.clock.s j then
        (a.released.completed j hj).positive true
          (ClockEntry.originalJoined B.clock j (BH.blockVector B.clock j v)) p
      else 0
    else 0
  full : ∀ v, ‖pre v‖ = ‖T.original v‖
  fallback : ∀ v, ∀ᵐ p ∂sectionMeasure a R, (labelAt t p).2.2.2.2.2.1 = false →
    a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o) (pre v p) = pre v p
  flags : ∀ D, MeasurableSet D → ∀ v,
    pre (T.labels.P D (T.original v)) =ᵐ[sectionMeasure a R] fun p =>
      fibreTest a (labelAt t p) D (pre v p)
  coherent : ∀ g, Amplitude g → annularPart c a.e g =ᵐ[volume] g → ∀ v,
    pre (T.displacement g (T.original v)) =ᵐ[sectionMeasure a R] fun p =>
      if (labelAt t p).2.2.2.2.2.1 then
        a.released.spatial.split.right.pull (a.released.incident.weyl p.2.2 g) (pre v p)
      else pre v p

/-- Compare after the actual working cut. Reapplying the full isometry
also controls components perpendicular to its range. Keep both kinds
of failure in the norm. -/
def ReturnChart.recovers {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (v : x.H.E) (m : ℕ) : Prop :=
  let P := a.released.placement R
  let stopped := f.stopped.symm v
  let returned := T.decode R t v
  let working := P.output.read (P.working stopped)
  let out := (P.output.square (P.working stopped)).toLp working
  let U := a.released.whole R hR t true
  let u := C.pre returned
  ‖u - U.toContinuousLinearMap.adjoint out‖ +
    ‖U u - out‖ + ‖returned - T.live returned‖ + ‖stopped - P.working stopped‖ ≤ (R^m)⁻¹

/-- The full product is pulled back once. The empty complement, the
annular failure and the orthogonal defect all give the flat outcome. -/
def pressure (R t : ℝ) (v : x.H.E) (word : List (Fin 4 → Amp)) (flat : List Amp) : ℂ :=
  let y := T.decode R t v
  let u := T.coefficients.read (T.original y)
  HeldRead.flatRead x flat * (‖y-T.original y‖^2 : ℝ) +
    ∫ l, ev (u l) (HeldRead.pressureWord a l.2.2.2.2.2.1 (centre l) word flat) ∂T.measure

end TerminalDecoder

structure OnInputs (a : QG.Canonical.BH.Inputs B) where
  placementLaw : ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ hR : 0 < R,
    ∀ t ∈ Set.Icc (QG.Canonical.BH.startTime B R)
      (max 120 (200*(QG.Canonical.BH.mf B.pair i)^3-δ)*R^3),
      a.released.transfers R hR t (QG.Canonical.BH.actual B.pair w i R t) m
  annulus : AnnularSplit a
  spatialFlags : SpatialFlags annulus
  commonMeasure : ∀ R j, (a.released.placement R).labelMeasure =
    (a.released.placement (r j)).labelMeasure
  terminal : TerminalDecoder a
  instrument : HeldRead.OnInputs a
  chart : ∀ R t, terminal.ReturnChart R t
  unloaded : ∀ᶠ R in atTop, ∀ t ∈ Set.Icc (QG.Canonical.BH.startTime B R) (120*R^3),
    ∀ word flat, (∀ g ∈ word, ∀ j, Amplitude (g j)) → (∀ g ∈ flat, Amplitude g) →
      terminal.pressure R t (elapsed x t x.o) word flat = HeldRead.flatRead x flat
  recovery : ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ hR : 0 < R,
    ∀ t ∈ Set.Icc (QG.Canonical.BH.startTime B R)
      (max 120 (200*(QG.Canonical.BH.mf B.pair i)^3-δ)*R^3),
      (chart R t).recovers hR (QG.Canonical.BH.actual B.pair w i R t) m
  lower : ∀ n > 0, ∀ σ heads y Q, spinFrame Q →
    lowerCentre σ heads y Q (a.centre n σ heads y Q)
  sameCorner : ∀ X, QG.Canonical.BH.UnusedCorner (a.conversion X) a.read.vac
  record : Hilbert
  enter : ℝ → Between x.H record
  labels : Spectral record Tag
  matrixLaw : ∀ t v, labels.law (enter t v) = B.Y.μ t v
  retained : ℝ → x.H.E → ∀ n, Measure (Tag × PositionRecord n)
  retainedLabels : ∀ t v, (Measure.sum fun n => (retained t v n).map Prod.fst) = B.Y.μ t v
  retainedCentre : ∀ t v n, ∀ᵐ p ∂retained t v n, p.2.2.2.2.1 = centre p.1
  retainedLaw : ∀ R t v j, B.clock.s.floor ≤ j → ∀ b z,
    (∃ k : ℤ, b = k*weight B.clock.s j ∧ 0 < b) →
    (∃ k : ℕ, z = k*B.clock.s.ζ j ∧ z ≤ 1/8) →
    ∀ E (S : ∀ n, Set (PositionRecord n)), MeasurableSet E → (∀ n, MeasurableSet (S n)) →
    ∀ ne vac, ∃ m : ℝ → ℝ, Integrable m ∧
      (∀ᵐ u ∂volume, conditionalRecords annulus
        (BH.analysed B.clock B.Y.Z j b z (a.released.line R t v j) u) S (m u) ne vac) ∧
      (∑' n, (retained t v n).real {p | p.1 ∈ cell j b z E Set.univ ne vac ∧ p.2 ∈ S n}) =
        ∫ u in {u | t-u ∈ E ∧ u ∈ aboveDelay B.clock.s j}, m u
  noBothVacuum : ∀ R t v j b z, ∀ᵐ u ∂volume.restrict (aboveDelay B.clock.s j),
    let y := a.released.line R t v j
    let h := BH.analysed B.clock B.Y.Z j b z y u
    ⟪annulus.split.pair annulus.restVacuum annulus.annularVacuum,h⟫_ℂ = 0
  flags : ∀ R t v j, B.clock.s.floor ≤ j → ∀ b z,
    (∃ k : ℤ, b = k*weight B.clock.s j ∧ 0 < b) →
    (∃ k : ℕ, z = k*B.clock.s.ζ j ∧ z ≤ 1/8) →
    ∀ E S, MeasurableSet E → MeasurableSet S → ∀ ne vac,
    ∃ m : ℝ → ℝ, Integrable m ∧
      (∀ᵐ u ∂volume, conditionalMass annulus
        (BH.analysed B.clock B.Y.Z j b z (a.released.line R t v j) u) S (m u) ne vac) ∧
      (B.Y.μ t v).real (cell j b z E S ne vac) =
        ∫ u in {u | t-u ∈ E ∧ u ∈ aboveDelay B.clock.s j}, m u
  coefficientLaw : ∀ R t v j, B.clock.s.floor ≤ j → ∀ b z,
    (∃ k : ℤ, b = k*weight B.clock.s j ∧ 0 < b) →
    (∃ k : ℕ, z = k*B.clock.s.ζ j ∧ z ≤ 1/8) →
    ∀ D : Set Front.Fine, MeasurableSet D →
    let P := a.released.placement R
    let m := (a.read.L.law (a.read.enter v)).map (Front.redated t)
    m {q | selected q.1 ∧ q.1.1 = j ∧ total q.1 = b ∧ q.1.2.2.1 = z ∧ q ∈ D} =
      ∫⁻ u in aboveDelay B.clock.s j,
        ∫⁻ p in {p | let q := fineAt t u p
          selected q.1 ∧ q.1.1 = j ∧ total q.1 = b ∧ q.1.2.2.1 = z ∧ q ∈ D},
          ENNReal.ofReal (‖(P.source j b z).read
            (a.read.vac (BH.analysed B.clock B.Y.Z j b z (a.released.line R t v j) u)) p‖^2)
            ∂P.labelMeasure.prod volume

end QG.Canonical.IncidentCalibration

namespace QG.Canonical
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : BH.System w f J F}

/-- The two readings and the realising input use the same system. -/
structure MassLoss (B : BH.System w f J F) : Prop where
  hawking : Hawking w F J
  both : ∀ i, BH.BareReadings B i ∧ BH.Outgoing B.H B.Y B.travel i ∧
    BH.Angular.packets B.H B.Y B.travel i
  incident : ∃ a : BH.Inputs B, Nonempty (IncidentCalibration.OnInputs a)

theorem MassLoss.readings (h : MassLoss B) : MassReadings B := ⟨h.hawking, h.both⟩

/-- One incident transform for every occupied superposition before opening,
including the powered entrance and each idle column on the same clock. -/
def BH.Inputs.onOccupation (a : BH.Inputs B) (A : BH.Occupation B) (b : Radius) : Prop :=
  (∃ I : IncidentCalibration.OnInputs a, ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
    ∀ t ∈ Set.Icc (BH.startTime B R) (max 120 (BH.sourceEnd B.pair i - δ)*R^3),
    ∀ u : Letters.E, ‖u‖ ≤ 1 →
      (I.chart R t).recovers (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
        ((A.cols i R h).atTime t u) m) ∧ a.released.calibrated b.b ∧
  ∀ i (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
    ∀ t ∈ Set.Icc (BH.startTime B R) (max 120 (BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        let v := (A.cols i R h).atTime t u
        a.released.transfers R (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) t v m ∧
        (t ≤ 120*R^3 → ‖ordinary x v - f.stopped.symm v‖ ≤ (R^m)⁻¹)

end QG.Canonical
