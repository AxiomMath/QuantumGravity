import QG.Canonical.BlackHoles.CompactModes
import QG.Canonical.BlackHoles.GuideOffset

/-! Volume V · The old receipt exchanges an enlarged compact field list with independent
ordinary guide modes. -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.OldExchange
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape

abbrev Mode := ℕ × ℝ
abbrev Packet := Mode → ℂ
abbrev Sector (n : ℕ) := Fin n → Mode

def modes (I : Set ℕ) : Measure Mode := (Measure.count.restrict I).prod volume
def momenta (I : Set ℕ) (n : ℕ) : Measure (Sector n) := Measure.pi fun _ => modes I

def pair (I : Set ℕ) (f g : Packet) : ℂ := ∫ p, conj (f p) * g p ∂modes I
def motion (q : ℝ) (f : Packet) : Packet := fun p => forward 1 q |p.2| * f p
def energy {n : ℕ} (p : Sector n) : ℝ := ∑ i, |(p i).2|

def symmetric (I : Set ℕ) {n : ℕ} (f : Sector n → ℂ) :=
  MemLp f 2 (momenta I n) ∧
  ∀ σ : Equiv.Perm (Fin n), ∀ᵐ p ∂momenta I n, f (p ∘ σ) = f p

def sectorPair (I : Set ℕ) {n : ℕ} (f g : Sector n → ℂ) : ℂ :=
  ∫ p, conj (f p) * g p ∂momenta I n

/-- A countable family of full real momentum lines. The price and the
line counts act by multiplication on the whole symmetric Fock space. -/
structure GuideFock (H : Hilbert) (I : Set ℕ) where
  wave : ∀ n, H.E →ₗ[ℂ] (Sector n → ℂ)
  valid : ∀ n v, symmetric I (wave n v)
  inner : ∀ v w, HasSum (fun n => sectorPair I (wave n v) (wave n w)) ⟪v,w⟫_ℂ
  full : ∀ f : ∀ n, Sector n → ℂ, (∀ n, symmetric I (f n)) →
    Summable (fun n => (sectorPair I (f n) (f n)).re) → ∃ v, ∀ n, wave n v =ᵐ[momenta I n] f n
  exponential : Packet → H.E
  coherent : ∀ f, MemLp f 2 (modes I) → ∀ n,
    wave n (exponential f) =ᵐ[momenta I n] fun p => (∏ i, f (p i)) / Real.sqrt n.factorial
  dense : Dense (Submodule.span ℂ (exponential '' {f | MemLp f 2 (modes I)}) : Set H.E)
  displace : Packet → Unitary H H
  ordinary : ∀ f g, MemLp f 2 (modes I) → MemLp g 2 (modes I) →
    displace f (exponential g) = Complex.exp (-(pair I f f)/2 - pair I f g) • exponential (f+g)
  price : Spectrum H
  spectral : ∀ S, MeasurableSet S → ∀ n v,
    wave n (price.P S v) =ᵐ[momenta I n] fun p => if energy p ∈ S then wave n v p else 0
  free : ∀ q n v, wave n (price.bounded (forward 1 q) v) =ᵐ[momenta I n]
    fun p => forward 1 q (energy p) * wave n v p
  number : Spectrum H
  whole : ∀ S, MeasurableSet S → ∀ n v,
    wave n (number.P S v) =ᵐ[momenta I n] fun p => if (n : ℝ) ∈ S then wave n v p else 0
  lineNumber : ℕ → Spectrum H
  lineCount : ∀ j S, MeasurableSet S → ∀ n v, wave n ((lineNumber j).P S v) =ᵐ[momenta I n]
    fun p => if ((Finset.univ.filter fun i => (p i).1 = j).card : ℝ) ∈ S then wave n v p else 0

def GuideFock.vacuum {H : Hilbert} {I : Set ℕ} (A : GuideFock H I) := A.exponential 0

def insertLine (j : ℕ) (f : Wave) : Packet := fun p => if p.1 = j then f p.2 else 0

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {P : Tape} {D : Receiver t L P}
  {E : Base x d R} {Y : Engine E}

/-- The old and fresh guides form a physical tensor product. Both
charges are absolute in the same units as `Lines.charge`. -/
structure Guides (G : Lines Y D) (oldModes : Amp → Unitary G.guides G.guides)
    (oldCount : Spectrum G.guides) where
  old : Hilbert
  fresh : Hilbert
  split : Split old fresh G.guides
  angular : Set ℕ
  oldFock : GuideFock old angular
  freshLine : t.Port ↪ ℕ
  freshFock : GuideFock fresh (Set.range freshLine)
  radial : Amp → Packet
  radialL2 : ∀ f, Amplitude f → MemLp (radial f) 2 (modes angular)
  radialLinear : ∀ (a b : ℂ) f g, Amplitude f → Amplitude g →
    radial (a • f + b • g) =ᵐ[modes angular] a • radial f + b • radial g
  radialInner : ∀ f g, Amplitude f → Amplitude g →
    pair angular (radial f) (radial g) = pairAmp f g
  radialPositive : ∀ f, Amplitude f → ∀ᵐ p ∂modes angular, p.2 ≤ 0 → radial f p = 0
  radialFree : ∀ q f, Amplitude f →
    radial (freeFlight (c.length*q) f) =ᵐ[modes angular] motion q (radial f)
  oldAction : ∀ f, Amplitude f →
    unitaryOp (oldModes f) = split.left.pull (unitaryOp (oldFock.displace (radial f)))
  freshAction : ∀ u f, MemLp f 2 volume →
    unitaryOp (G.modes u f) = split.right.pull (unitaryOp (freshFock.displace (insertLine (freshLine u) f)))
  freshBand : ∀ u q m, MemLp (D.G u m q) 2 volume ∧ ∀ᵐ p ∂volume, p ≤ 0 → D.G u m q p = 0
  oldPopulation : ∀ S, MeasurableSet S → oldCount.P S = split.left.pull (oldFock.number.P S)
  freshPopulation : ∀ u S, MeasurableSet S →
    (G.number u).P S = split.right.pull ((freshFock.lineNumber (freshLine u)).P S)
  absolute : ∀ q v w, G.charge.bounded (forward 1 q) (split.pair v w) =
    split.pair (oldFock.price.bounded (forward 1 q) v) (freshFock.price.bounded (forward 1 q) w)
  absoluteLaw : ∀ v w, G.charge.law (split.pair v w) =
    Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((oldFock.price.law v).prod (freshFock.price.law w))
  origin : G.charge.P {0} (split.pair oldFock.vacuum freshFock.vacuum) =
    split.pair oldFock.vacuum freshFock.vacuum

/-- Fix the compact list once. The passive moving basis stays in its
span, and every occupation uses the same compact conjugation. -/
structure FieldList (x : Realized c) (ι : Type) [Fintype ι] (region : Algebra x.H) (R δ : ℝ) where
  reference : ι → Amp
  size : ℕ
  axis : Fin size → Amp
  moving : ℝ → ι → Amp
  control : CompactModes.Control x δ
  fixed : Columns x.H (Fin size → ℕ)
  fixedInstalled : CompactModes.Installed control axis region fixed
  frame : ℝ → Columns x.H (ι → ℕ)
  installed : ∀ q, CompactModes.Installed control (moving q) region (frame q)
  number : Spectrum x.H
  count : ∀ S, MeasurableSet S → ∀ n v,
    number.P S (fixed.V n v) = if ((∑ i, n i : ℕ) : ℝ) ∈ S then fixed.V n v else 0
  within : ∀ q i, ∃ h ∈ Submodule.span ℂ (Set.range axis), moving q i =ᵐ[volume] h
  complement : ∀ q, ℕ → Op (frame q).rem
  complete : ∀ q v, HasSum (fun l => complement q l v) v
  whole : ∀ q l n v,
    number.P {(((∑ i, n i) + l : ℕ) : ℝ)} ((frame q).V n v) =
      (frame q).V n (complement q l v)
  referenceUnit : ∀ i j, Amplitude (reference i) ∧
    pairAmp (reference i) (reference j) = if i = j then 1 else 0
  moves : ∀ q ∈ Set.Icc (loadTime R+1) (loadTime R+2), ∀ i,
    normAmp (moving q i - freeFlight (c.length*(q-loadTime R)) (reference i)) ≤ δ

/-- All occupations of the moving memory frame, with the remaining old
guide still present and counted. -/
structure MemoryFrame {H : Hilbert} {I : Set ℕ} (A : GuideFock H I)
    (ι : Type) [Fintype ι] (axis : ι → Packet) (R : ℝ) where
  columns : ℝ → Columns H (ι → ℕ)
  vacuum : ∀ q, ∃ v, (columns q).V 0 v = A.vacuum
  coherent : ∀ q (z : ι → ℂ) v,
    let f := ∑ i, z i • motion (q-loadTime R) (axis i)
    HasSum (fun n : ι → ℕ =>
      (∏ i, z i ^ n i / Real.sqrt (n i).factorial) • (columns q).V n v)
      (Real.exp ((∑ i, ‖z i‖^2)/2) • A.displace f ((columns q).V 0 v))
  complement : ∀ q, ℕ → Op (columns q).rem
  complete : ∀ q v, HasSum (fun j => complement q j v) v
  whole : ∀ q j n v,
    A.number.P {(((∑ i, n i) + j : ℕ) : ℝ)} ((columns q).V n v) =
      (columns q).V n (complement q j v)

end QG.Canonical.OldExchange
