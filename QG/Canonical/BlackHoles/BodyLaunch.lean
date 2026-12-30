import QG.Canonical.BlackHoles.GuideOffset
import QG.ScalarModel.BlackHoles.Drive
import QG.Canonical.BlackHoles.RelayBank
import QG.Canonical.BlackHoles.OldExchange
import Mathlib.Data.Sym.Card

/-! Volume V · Body-first transfer and the old receiver. The compact drive uses one
vacuum-compressed positive exchange. The old receipt uses the same incoming packet axes,
register and physical clock. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Classical

namespace QG.Canonical.BodyLaunch
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape

variable {c : Constants} {x : Realized c} {w : Field x}
  {r : Radius} {p : Body.Calibration r}

/-- On these shifted hard rows the low contribution to the table is the
travelling price, and the filling charge lies in the stated cell. -/
def spectralSection (p : Body.Calibration r) (x : Realized c) (R : ℝ)
    (first : ℕ) (cell : Set ℝ) : Set x.H.E :=
  closure (Submodule.span ℂ {v | ∃ m ≥ first, ∃ (n : ℕ) (g : Space3 → Sector n),
    let a := (m : ℝ)^4
    (∀ h, Body.marker a true h ≠ 0 → ¬ outerBand R h) ∧
    (∀ k, k ≠ n+3 → x.F.wave k v =ᵐ[volume] 0) ∧
    x.F.wave (n+3) v =ᵐ[volume] Body.sectionWave p x a true true Set.univ
      (fun q k s => if Body.charge p true (a * Body.bandSum c k (Body.filling a)) ∈ cell ∧
        (∀ j, frequency c (k j) ∈ Body.low a ↔ outerBand R (frequency c (k j)))
        then g q k s else 0)} : Set x.H.E)

variable {d : Mesh} {R : ℝ}

def liftField (E : Base x d R) (A : Op x.H) : Op E.kit.H :=
  pullOp E.placed.symm (E.kit.split.left.pull A)

def bodyVector (E : Base x d R) (v : x.H.E) (u : E.internal.E) : E.kit.H.E :=
  E.placed (E.kit.split.pair v (E.extras.pair u E.frame.initial))

def physicalArc {K : Hilbert} (g : Pulse K) (v : ℝ) :=
  Real.pi / 2 * ∫ q in g.first..v, g.shape q

/-- An exchange on a single compact physical list, with zero generator
on the vacuum and on the overflow of the transferred list. -/
structure CompactBody (w : Field x) (region : Algebra x.H) where
  n : ℕ
  frame : OscFrame w (Fin n)
  support : frame.axes Set.univ ⊆ region
  cap : ℕ
  matrix : ℝ → (Fin n → ℕ) → (Fin n → ℕ) → ℂ
  vacuum : ∀ q a, matrix q 0 a = 0 ∧ matrix q a 0 = 0

def CompactBody.generator {region : Algebra x.H} (K : CompactBody w region) (q : ℝ) : Op x.H :=
  let indices := (Fintype.piFinset fun _ : Fin K.n => Finset.range (K.cap+1)).filter
    fun a => (∑ i, a i) ≤ K.cap
  ∑ a ∈ indices, ∑ b ∈ indices, K.matrix q a b •
    (K.frame.V a).toContinuousLinearMap.comp (K.frame.V b).toContinuousLinearMap.adjoint

def exchangeGenerator {H : Hilbert} (nonvac exchange : Op H) : Op H :=
  nonvac + Complex.I • (exchange - exchange.adjoint)

def fieldShell (x : Realized c) (R C : ℝ) : Algebra x.H :=
  supportedLabels x {p | 3 * R * c.length < ‖p‖ ∧ ‖p‖ < C * R^3 * c.length}

variable {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {P : Tape}

abbrev OldIndex (D : Receiver t L P) := {j : Fin P.n // j ∈ D.old}
abbrev OldString (D : Receiver t L P) := ∀ j : OldIndex D, Fin (P.digits j.val)
abbrev OldRegister (D : Receiver t L P) := Register (OldString D)

def oldPart (D : Receiver t L P) (b : P.String) : OldString D := fun j => b j.val

def oldNumber (D : Receiver t L P) (b : OldString D) : ℕ := ∑ j, (b j).val

def oldTime (c : Constants) (f : Amp) (q : ℝ) : Amp := freeFlight (c.length * q) f

/-- The inherited lattice retains its dates. Add every remaining
direction, including the prompt, at the join. -/
structure OldList (D : Receiver t L P) (lattice : Tape) (packet : Fin lattice.n → Amp) where
  axis : OldIndex D → Amp
  orthogonal : ∀ i j, pairAmp (axis i) (axis j) = if i = j then 1 else 0
  band : ∀ i, Annular (axis i) ∧ ∀ k ∈ tsupport (axis i), outerBand R (frequency c k)
  fromLattice : Fin lattice.n ↪ OldIndex D
  sameLattice : ∀ i, axis (fromLattice i) = packet i ∧
    P.time (fromLattice i).val = lattice.time i
  atJoin : ∀ i ∉ Set.range fromLattice, P.time i.val = 120

def oldWeylMatrix (D : Receiver t L P) (a : OldIndex D → ℂ)
    (b b' : OldString D) : ℂ :=
  ∏ j, GuideOffset.weylEntry (a j) (b j).val (b' j).val

def guideAlgebra {E : Base x d R} {Y : Engine E} {D : Receiver t L P} (G : Lines Y D)
    (U : Amp → Unitary G.guides G.guides) (q : ℝ) (axis : OldIndex D → Amp) (B : P.Part) :
    Algebra G.guides :=
  generated {A | ∃ a : OldIndex D → ℂ, (∀ i, i.val ∉ B → a i = 0) ∧
    A = unitaryOp (U (∑ i, a i • oldTime c (axis i) (q - loadTime R)))}

variable {E : Base x d R} {Y : Engine E} {D : Receiver t L P}
  {G : Lines Y D} {lattice : Tape} {packet : Fin lattice.n → Amp}
  {M N H : Hilbert}

structure OldReceipt (G : Lines Y D) (read : GuideOffset.FullRead G)
    (list : OldList (c := c) D lattice packet) (split : Sides x R) (src : Iso M split.O)
    (input : Iso M (OldRegister D)) (g : Pulse E.kit.H) (price : Spectrum x.H)
    (load : Split M N H) (body : ℝ → ℝ → N.E → split.Z.E) (C ε δ : ℝ) where
  fieldCode : Iso (OldRegister D) split.O
  incoming : fieldCode.comp input = src
  fieldWeyl : ∀ a b b' v v',
    let A := x.F.D (∑ i, a i • list.axis i)
    ⟪split.divide.pair (fieldCode (ket b)) v, A (split.divide.pair (fieldCode (ket b')) v')⟫_ℂ =
      oldWeylMatrix D a b b' * ⟪v,v'⟫_ℂ
  unlistedVacuum : ∀ f, Amplitude f →
    (∀ᵐ k ∂volume, outerBand R (frequency c k) ∨ f k = 0) →
    (∀ i, pairAmp (list.axis i) f = 0) → ∀ u u' v v',
      ⟪split.divide.pair (src u) v, x.F.D f (split.divide.pair (src u') v')⟫_ℂ =
        Complex.exp (-(pairAmp f f) / 2) * ⟪u,u'⟫_ℂ * ⟪v,v'⟫_ℂ
  memory : ℝ → Iso (OldRegister D) G.guides
  modes : Amp → Unitary G.guides G.guides
  weyl : ∀ f g, Amplitude f → Amplitude g →
    unitaryOp (modes f) * unitaryOp (modes g) =
      cis (-(pairAmp f g).im) • unitaryOp (modes (f+g))
  separate : ∀ f, Amplitude f → ∀ u g, MemLp g 2 volume →
    Commute (unitaryOp (modes f)) (unitaryOp (G.modes u g))
  vacuum : G.other.E
  stock : E.vacuum = G.system.pair
    (memory (loadTime R) (ket (fun j => ⟨0, P.positive j.val⟩))) vacuum
  free : ∀ q b v, G.charge.bounded (forward 1 b) (memory q v) = memory (q+b) v
  modeFree : ∀ f, Amplitude f → ∀ b v,
    G.charge.bounded (forward 1 b) (modes f v) =
      modes (oldTime c f b) (G.charge.bounded (forward 1 b) v)
  memoryWeyl : ∀ q a b b',
    let A := modes (∑ i, a i • oldTime c (list.axis i) (q - loadTime R))
    ⟪memory q (ket b), A (memory q (ket b'))⟫_ℂ = oldWeylMatrix D a b b'
  observedWeyl : ∀ q ≥ loadTime R+2, ∀ a b b',
    let A := modes (∑ i, a i • oldTime c (list.axis i) (q - loadTime R))
    ⟪read.embed q (ket b), A (read.embed q (ket b'))⟫_ℂ =
      if identical P D.oldᶜ b b' then oldWeylMatrix D a (oldPart D b) (oldPart D b') else 0
  detector : ∀ q ≥ loadTime R+2, ∀ B : P.Part, B ⊆ D.old →
    ∀ A ∈ P.algebra B, (G.detector q).pull A ∈ guideAlgebra G modes q list.axis B
  routed : ∀ q ≥ loadTime R+2, ∀ A ∈ P.algebra D.old, ∀ b b',
    ⟪ket b,A (ket b')⟫_ℂ = if identical P D.oldᶜ b b' then
      ⟪memory q (ket (oldPart D b)), (G.detector q).pull A (memory q (ket (oldPart D b')))⟫_ℂ
      else 0
  empty : split.O.E
  fieldVacuum : ‖empty‖ = 1 ∧ ∃ z, ‖z‖ = 1 ∧ split.divide.pair empty z = x.o
  oldPrice : Spectrum split.O
  fieldFree : ∀ b u v, price.bounded (forward 1 b) (split.divide.pair u v) =
    split.divide.pair (oldPrice.bounded (forward 1 b) u) v
  before : ℝ → ℝ → Iso H E.kit.H
  after : ℝ → ℝ → Iso H E.kit.H
  beforeAction : ∀ q ρ u v, before q ρ (load.pair u v) =
    E.install (x.J (split.divide.pair (oldPrice.bounded (forward 1 (q-ρ-loadTime R)) (src u))
      (body q ρ v)))
  afterAction : ∀ q ρ u v, after q ρ (load.pair u v) =
    bodyVector E (x.J (split.divide.pair empty (body q ρ v)))
      (G.system.pair (memory (q-ρ) (input u)) vacuum)
  guideCount : Spectrum G.guides
  guides : OldExchange.Guides G modes guideCount
  guideSpectrum : guideCount.P (Set.range (Nat.cast : ℕ → ℝ)) = 1
  guideRotation : ∀ q f, Amplitude f →
    let N := guideCount.bounded (forward 1 q)
    N * unitaryOp (modes f) = unitaryOp (modes (cis (-q) • f)) * N
  guideFree : ∀ S, MeasurableSet S → ∀ q,
    Commute (guideCount.P S) (G.charge.bounded (forward 1 q))
  occupations : ∀ q b,
    guideCount.P {(oldNumber D b : ℝ)} (memory q (ket b)) = memory q (ket b)
  cap : ℕ
  capacity : ∀ i : OldIndex D, cap < P.digits i.val
  capPrice : (cap : ℝ) ≤ C * R^(2+ε)
  rank : ℕ
  fieldList : OldExchange.FieldList x (Fin rank) (fieldShell x R C) R δ
  sizes : rank ≤ fieldList.size ∧ (fieldList.size : ℝ) ≤ C * R^C
  recorded : OldIndex D ↪ Fin rank
  recordedReference : ∀ i, fieldList.reference (recorded i) = list.axis i
  offsets : ∀ q ∈ Set.Icc (loadTime R+1) (loadTime R+2), ∀ ρ ∈ Set.Icc (-width R) (width R),
    ∀ i, ∃ f ∈ Submodule.span ℂ (Set.range (fieldList.moving q)),
      normAmp (f - oldTime c (list.axis i) (q-ρ-loadTime R)) ≤ δ
  memoryFrame : OldExchange.MemoryFrame guides.oldFock (Fin rank)
    (fun i => guides.radial (fieldList.reference i)) R
  memoryCode : ∀ q, ∃ v, (memoryFrame.columns q).V 0 v = guides.oldFock.vacuum ∧
    ∀ b, memory q (ket b) = guides.split.pair ((memoryFrame.columns q).V
      (fun i => ∑ j : OldIndex D, if recorded j = i then (b j).val else 0) v) guides.freshFock.vacuum
  jointCount : Spectrum E.kit.H
  countBoth : ∀ q S, MeasurableSet S → ∀ (n m : Fin rank → ℕ) l k u v fresh a y,
    let old := (memoryFrame.columns q).V m (memoryFrame.complement q k v)
    let field := (fieldList.frame q).V n (fieldList.complement q l u)
    let z := RelayBank.placed E field (G.system.pair (guides.split.pair old fresh) a) y
    jointCount.P S z = if (((∑ i, n i) + (∑ i, m i) + l + k : ℕ) : ℝ) ∈ S then z else 0
  swap : ℝ → Unitary E.kit.H E.kit.H
  applied : ∀ q ∈ Set.Icc g.first g.last, g.applied q = unitaryOp (swap q)
  involution : ∀ q v, swap q (swap q v) = v
  exchanges : ∀ q (n m : Fin rank → ℕ) l k u v fresh a y,
    let put := fun n m => RelayBank.placed E ((fieldList.frame q).V n (fieldList.complement q l u))
      (G.system.pair (guides.split.pair
        ((memoryFrame.columns q).V m (memoryFrame.complement q k v)) fresh) a) y
    (∑ i, n i) + (∑ i, m i) + l + k ≤ cap → swap q (put n m) = put m n
  overflow : ∀ q v,
    let tail := (1 - jointCount.P (Set.Iic (cap : ℝ))) v
    swap q tail = tail
  localSwap : ∀ q, unitaryOp (swap q) ∈ generated
    ((liftField E '' fieldShell x R C) ∪
      {A | ∃ T : Op guides.old, A = pullOp E.placed.symm (E.kit.split.right.pull
        (E.extras.left.pull (G.system.left.pull (guides.split.left.pull T))))})
  generator : ∀ q, g.op q = (Real.pi / 2 * g.shape q) • (1 - unitaryOp (swap q))
  transfer : ∀ q ∈ Set.Icc g.first g.last, ∀ ρ ∈ Set.Icc (-width R) (width R),
    ∀ v, ‖v‖ ≤ 1 →
      ‖swap q (before q ρ v) - after q ρ v‖ + ‖swap q (after q ρ v) - before q ρ v‖ ≤ δ

def oldGenerators (G : Lines Y D) (U : Amp → Unitary G.guides G.guides)
    (q : ℝ) (axis : OldIndex D → Amp) (B : P.Part) : Algebra G.guides :=
  {A | ∃ a : OldIndex D → ℂ, (∀ i, i.val ∉ B → a i = 0) ∧
    A = unitaryOp (U (∑ i, a i • oldTime c (axis i) (q - loadTime R)))}

/-- The same physical old and completed fresh quadratures generate every
joint pull on the full carrier, including directions outside the tape code. -/
def measuredAlgebra (G : Lines Y D) (U : Amp → Unitary G.guides G.guides)
    (q : ℝ) (axis : OldIndex D → Amp) (B : P.Part) : Algebra G.guides :=
  generated (oldGenerators G U q axis B ∪ GuideOffset.freshGenerators G q B)

/-- A fresh basis has the rest frequency removed. Restore that phase
when comparing the same digit observables at different physical dates. -/
def tapePhase (D : Receiver t L P) (B : P.Part) (b : ℝ) : Op P.H :=
  ∑ a : P.String,
    forward 1 b (∑ u, price t u * ∑ m : GuideOffset.Mode R,
      if D.fresh u m ∈ B then ((a (D.fresh u m)).val : ℝ) else 0) • diag a

structure JointRead (G : Lines Y D) (read : GuideOffset.FullRead G)
    (axis : OldIndex D → Amp) (U : Amp → Unitary G.guides G.guides) where
  pulls : ∀ q ≥ loadTime R+2, ∀ B : P.Part, B ⊆ GuideOffset.completed D q ∪ D.old →
    ∀ A ∈ P.algebra B, (G.detector q).pull A ∈ measuredAlgebra G U q axis B
  columns : ℝ → (B : P.Part) → Columns G.guides (↥B → ℕ)
  factor : ∀ q ≥ loadTime R+2, ∀ B : P.Part, B ⊆ GuideOffset.completed D q ∪ D.old →
    ∀ A ∈ P.algebra B, ∃ K : (↥B → ℕ) → (↥B → ℕ) → ℂ, ∀ n n' v v',
      ⟪(columns q B).V n v, (G.detector q).pull A ((columns q B).V n' v')⟫_ℂ =
        K n n' * ⟪v,v'⟫_ℂ
  carrierWeyl : ∀ q ≥ loadTime R+2, ∀ (B : P.Part), B ⊆ GuideOffset.completed D q ∪ D.old →
    ∀ (a : OldIndex D → ℂ) (f : t.Port → GuideOffset.Mode R → ℂ) n n' v v',
    let old := unitaryOp (U (∑ i, (if i.val ∈ B then a i else 0) •
      oldTime c (axis i) (q - loadTime R)))
    let fresh := GuideOffset.freshWeyl G q B f
    ⟪(columns q B).V n v, (old * fresh) ((columns q B).V n' v')⟫_ℂ =
        ((∏ i : OldIndex D, if h : i.val ∈ B then
          GuideOffset.weylEntry (a i) (n ⟨i.val,h⟩) (n' ⟨i.val,h⟩) else 1) *
        ∏ u : t.Port, if L.recv u ≤ q then
          ∏ m : GuideOffset.Mode R, if h : D.fresh u m ∈ B then
            GuideOffset.weylEntry (f u m) (n ⟨D.fresh u m,h⟩) (n' ⟨D.fresh u m,h⟩) else 1
          else 1) * ⟪v,v'⟫_ℂ
  digitAction : ∀ q ≥ loadTime R+2, ∀ B : P.Part, B ⊆ GuideOffset.completed D q ∪ D.old →
    ∀ A ∈ P.algebra B, ∀ b b' : P.String, identical P Bᶜ b b' → ∀ v v',
      let n := fun j : ↥B => (b j.val).val
      let n' := fun j : ↥B => (b' j.val).val
      ⟪(columns q B).V n v, (G.detector q).pull A ((columns q B).V n' v')⟫_ℂ =
        ⟪ket b, A (ket b')⟫_ℂ * ⟪v,v'⟫_ℂ
  freeStorage : ∀ q ≥ loadTime R+2, ∀ B : P.Part, B ⊆ GuideOffset.completed D q ∪ D.old →
    ∀ b ≥ (0 : ℝ), ∀ A ∈ P.algebra B,
      let U := G.charge.bounded (forward 1 b)
      let V := tapePhase D B b
      U.adjoint * (G.detector (q+b)).pull A * U = (G.detector q).pull (V.adjoint * A * V)
  suffix : ∀ q ≥ loadTime R+2, ∀ B : P.Part, B ⊆ GuideOffset.completed D q ∪ D.old →
    ∀ q' ≥ q, ∀ A ∈ measuredAlgebra G U q' axis B,
      Commute (Y.schedule q') (pullOp E.placed.symm (E.kit.split.right.pull
        (E.extras.left.pull (G.system.left.pull A))))
  weyl : ∀ q ≥ loadTime R+2, ∀ (B : P.Part), B ⊆ GuideOffset.completed D q ∪ D.old →
    ∀ (a : OldIndex D → ℂ) (f : t.Port → GuideOffset.Mode R → ℂ) (b b' : P.String),
    let old := unitaryOp (U (∑ i, (if i.val ∈ B then a i else 0) •
      oldTime c (axis i) (q - loadTime R)))
    let fresh := GuideOffset.freshWeyl G q B f
    ⟪read.embed q (ket b), (old * fresh) (read.embed q (ket b'))⟫_ℂ =
      if identical P Bᶜ b b' then
        (∏ i : OldIndex D, if i.val ∈ B then
          GuideOffset.weylEntry (a i) (b i.val).val (b' i.val).val else 1) *
        ∏ u : t.Port, if L.recv u ≤ q then
          ∏ m : GuideOffset.Mode R, if D.fresh u m ∈ B then
            GuideOffset.weylEntry (f u m) (b (D.fresh u m)).val (b' (D.fresh u m)).val else 1
        else 1
      else 0

theorem JointRead.excludes {read : GuideOffset.FullRead G} {axis : OldIndex D → Amp}
    {U : Amp → Unitary G.guides G.guides} (J : JointRead G read axis U)
    {q : ℝ} (hq : loadTime R+2 ≤ q) {B : P.Part}
    (hB : B ⊆ GuideOffset.completed D q ∪ D.old) {A : Op P.H} (hA : A ∈ P.algebra B)
    {T : Op G.guides}
    (hT : T ∈ commutant (oldGenerators G U q axis B ∪ GuideOffset.freshGenerators G q B ∪
      (fun X => X.adjoint) '' (oldGenerators G U q axis B ∪ GuideOffset.freshGenerators G q B))) :
    Commute ((G.detector q).pull A) T :=
  J.pulls q hq B hB A hA T hT

abbrev CutString (B : P.Part) := ∀ j : ↥B, Fin (P.digits j.val)

def cut (B : P.Part) (b : P.String) : CutString B := fun j => b j.val

def cutNumber (B : P.Part) (b : CutString B) : ℕ := ∑ j, (b j).val

def occupations (B : P.Part) (k : ℕ) : Finset (CutString B) :=
  Finset.univ.filter (fun a => cutNumber B a ≤ k)

/-- Include distinct flag/default strings as additional labels when the read
uses them. A failed physical history need not carry a distinct extra label. -/
def occupied (B : P.Part) (k : ℕ) (flags : Finset (CutString B)) : Finset (CutString B) :=
  occupations B k ∪ flags

theorem occupations_card (B : P.Part) (k : ℕ) :
    (occupations B k).card ≤ (B.card + k).choose k := by
  classical
  let ms := fun a : ↥(occupations B k) =>
    Multiset.replicate (k - cutNumber B a.val) (none : Option ↥B) +
      ∑ j : ↥B, Multiset.replicate (a.val j).val (some j)
  have hcard (a : ↥(occupations B k)) : (ms a).card = k := by
    have hle : cutNumber B a.val ≤ k := (Finset.mem_filter.mp a.property).2
    simp only [ms, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
    change k - cutNumber B a.val + cutNumber B a.val = k
    exact Nat.sub_add_cancel hle
  have hcount (a : ↥(occupations B k)) (j : ↥B) : Multiset.count (some j) (ms a) = (a.val j).val := by
    simp [ms, Multiset.count_sum', Multiset.count_replicate]
  have hinj : Function.Injective (fun a => (⟨ms a, hcard a⟩ : Sym (Option ↥B) k)) := by
    intro a b h
    apply Subtype.ext
    funext j
    apply Fin.ext
    calc
      (a.val j).val = Multiset.count (some j) (ms a) := (hcount a j).symm
      _ = Multiset.count (some j) (ms b) := congrArg (fun s : Sym (Option ↥B) k =>
        Multiset.count (some j) s.val) h
      _ = (b.val j).val := hcount b j
  let : Fintype (Sym (Option ↥B) k) := Fintype.ofFinite _
  calc
    (occupations B k).card = Fintype.card ↥(occupations B k) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Sym (Option ↥B) k) := Fintype.card_le_of_injective _ hinj
    _ = (B.card + k).choose k := by
      rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_coe, Nat.add_right_comm]
      simp

theorem occupied_card (B : P.Part) (k : ℕ) (flags : Finset (CutString B)) :
    (occupied B k flags).card ≤ (B.card + k).choose k + flags.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_right (occupations_card B k) _)

structure CutRead (P : Tape) (marginal : Marginals P) where
  layout : ∀ B : P.Part, Unitary (Register (CutString B)) (marginal.H B)
  action : ∀ B (A : Op (Register (CutString B))) (b b' : P.String),
    ⟪ket b, marginal.read B (isometry (layout B).symm.toLinearIsometry A) (ket b')⟫_ℂ =
      if identical P Bᶜ b b' then ⟪ket (cut B b), A (ket (cut B b'))⟫_ℂ else 0

def occupiedProjection (labels : Finset (CutString B)) : Op (Register (CutString B)) :=
  ∑ a ∈ labels, diag a

theorem occupiedProjection_ket (labels : Finset (CutString B)) (a : CutString B) :
    occupiedProjection labels (ket a) = if a ∈ labels then ket a else 0 := by
  simp only [occupiedProjection, sum_apply, diag, mu, ScalarModel.outer,
    InnerProductSpace.rankOne_apply, ket, OrthonormalBasis.inner_eq_ite]
  by_cases ha : a ∈ labels
  · rw [ite_eq_left ha, Finset.sum_eq_single a]
    · simp
    · intro j _ h
      simp [h]
    · intro h
      exact (h ha).elim
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro j hj
    have h : j ≠ a := fun he => ha (he ▸ hj)
    simp [h]

theorem occupiedProjection_rank (labels : Finset (CutString B)) :
    Module.finrank ℂ (occupiedProjection labels).toLinearMap.range = labels.card := by
  let f := fun a : ↥labels => (ket a.val : (Register (CutString B)).E)
  have horth : Orthonormal ℂ f :=
    (EuclideanSpace.basisFun (CutString B) ℂ).orthonormal.comp _ Subtype.val_injective
  have hrange : (occupiedProjection labels).toLinearMap.range =
      Submodule.span ℂ (Set.range f) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change occupiedProjection labels v ∈ Submodule.span ℂ (Set.range f)
      simp only [occupiedProjection, sum_apply, diag, mu, ScalarModel.outer,
        InnerProductSpace.rankOne_apply]
      exact Submodule.sum_mem _ (fun a ha => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      refine ⟨ket a.val, ?_⟩
      change occupiedProjection labels (ket a.val) = ket a.val
      rw [occupiedProjection_ket, ite_eq_left a.property]
  rw [hrange, finrank_span_eq_card horth.linearIndependent, Fintype.card_coe]

def occupiedEffect {marginal : Marginals P} (K : CutRead P marginal)
    (B : P.Part) (labels : Finset (CutString B)) : Op P.H :=
  marginal.read B (isometry (K.layout B).symm.toLinearIsometry (occupiedProjection labels))

/-- Sum the simultaneous whole-guide number sectors allowed by the actual
weighted counter. The relay law supplies commutation of these projections. -/
def freshGuard (G : Lines Y D) : Op G.guides :=
  ∑ a ∈ Finset.univ.filter (fun a : t.Port → Fin (s₀+1) =>
    (∑ u, t.freq u * (a u).val) ≤ s₀),
    (List.ofFn fun u : t.Port => (G.number u).P {((a u).val : ℝ)}).prod

/-- Explicit routing premise from the whole-guide guards to the finite read.
This acts on all physical vectors in the guarded sector, before choosing
the logical input or conditioning on any return test. -/
structure OccupiedRead (G : Lines Y D) (oldCount : Spectrum G.guides) (oldCap : ℕ)
    (counter : Spectrum G.other) (marginal : Marginals P) where
  coords : CutRead P marginal
  flags : (B : P.Part) → Finset (CutString B)
  labels : (B : P.Part) → Finset (CutString B)
  budget : ∀ B, labels B ⊆ occupied B (oldCap+s₀) (flags B)
  wholeCounts : ∀ v : Y.H.E, (∀ s, Y.stock (RelayBank.conserved G counter s) v = v) →
    Y.stock (G.system.left.pull (freshGuard G)) v = v
  routing : ∀ q ≥ loadTime R+2, ∀ B : P.Part, B ⊆ GuideOffset.completed D q ∪ D.old →
    ∀ v : Y.H.E, Y.stock (G.system.left.pull (oldCount.P (Set.Iic (oldCap : ℝ)))) v = v →
      Y.stock (G.system.left.pull (freshGuard G)) v = v →
      G.deliver q (occupiedEffect coords B (labels B)) v = v

theorem conserved_atTime (G : Lines Y D) (counter : Spectrum G.other)
    (law : RelayBank.counterLaw G counter) (a : x.H.E)
    (initial : ∀ s, Y.stock (RelayBank.conserved G counter s) (Y.start a) = Y.start a)
    (q s : ℝ) : Y.stock (RelayBank.conserved G counter s) (Y.atTime q a) = Y.atTime q a := by
  have h := congrArg (fun A : Op Y.H => A (Y.start a)) ((law.2.2.1 s).2 q).eq
  change Y.stock (RelayBank.conserved G counter s) (Y.evolution q (Y.start a)) =
    Y.evolution q (Y.stock (RelayBank.conserved G counter s) (Y.start a)) at h
  change Y.stock (RelayBank.conserved G counter s) (Y.evolution q (Y.start a)) =
    Y.evolution q (Y.start a)
  exact h.trans (congrArg (fun v => Y.evolution q v) (initial s))

end QG.Canonical.BodyLaunch
