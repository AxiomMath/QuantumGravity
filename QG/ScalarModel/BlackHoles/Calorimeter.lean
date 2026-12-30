import QG.ScalarModel.BlackHoles.Chronology

/-! Volume V · The number and phase power experiments on the collected wave, with a
coherent sum before squaring. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} {D : Placement Y T} {A : Occupation B} {h : R ≥ A.first}
variable {L : Chart D} {N : Link D L}

structure Smoother where
  b : ℝ → ℝ
  even : Function.Even b
  time : smoothDensity b (-1) 1
  low : ℝ → ℝ
  last : smoothDensity low 0 1

def W (R : ℝ) := R^(5/4:ℝ)
def terminalWidth (R : ℝ) := R^3/Real.log R^2
def kernel (G : Smoother) (R t : ℝ) := G.b (t/W R)/W R
def finalKernel (G : Smoother) (R t : ℝ) := G.low (t/terminalWidth R)/terminalWidth R

abbrev Selection := Option (Finset ModeIndex × Band)
def measures (q : Selection) (i : ModeIndex) (k : ℝ) :=
  match q with | none => True | some (L,I) => i ∈ L ∧ k ∈ I.range

def limiting (F : Barrier) (q : Selection) (m : ℝ) :=
  match q with
  | none => alpha F/m^2
  | some (L,I) => ∑ i ∈ L, ∫ k in I.range, k*occupation F i (m*k)/(2*Real.pi)

def radial (c : Constants) (H : Harmonics) (g : Amp) (i : ModeIndex) (h : ℝ) :=
  h/(c.length^(3/2:ℝ)) *
    ∫ n : Angle, ∑ a, angularFiber H i n.val a * g ((h/c.length) • n.val) a ∂solid

def quadratic (x : Realized c) (N : ℕ) (b : Amp → Amp → ℂ) (M : Op x.H) :=
  0 ≤ M ∧ ∀ f g, Amplitude f → Amplitude g →
    ⟪x.F.expVec f,M (x.F.expVec g)⟫_ℂ =
      b f g * ∑ n ∈ Finset.range N, pairAmp f g ^ n / n.factorial

variable {s : Live B} (P : Opening B s.val)
def phAxis (c : Constants) (H : Harmonics) (i : ModeIndex) (I : Set ℝ)
    (f : Amp) (t : ℝ) :=
  Driven.Bplus (fun h => if h ∈ I then Real.sqrt h*radial c H f i h else 0) (-t)

def phForm (B : BH.System w f J F) (G : Smoother) (R t : ℝ) (D : Finset ModeIndex) (I : ModeIndex → Set ℝ)
    (f g : Amp) :=
  ∑ i ∈ D, ∫ v, kernel G R (t-v)*conj (phAxis c B.H i (I i) f v)*phAxis c B.H i (I i) g v

def counter (T : Table B) (s : Live B) (l : Bin) (a : ℕ) (e : ℝ) (v : x.H.E) :=
  let f := wave c B.H (T.atKey s).d l (-(a:ℤ))
  ∀ t g, Amplitude g →
    ⟪v,x.F.expVec (g+((cis t-1)*pairAmp f g) • f)⟫_ℂ = cis (t*e) * ⟪v,x.F.expVec g⟫_ℂ

structure Record (P : Opening B s.val) where
  emitted : ℕ → Word
  m : ℕ → ℕ
  initial : m 0 = P.initial
  down : ∀ a, m (a+1)+index (emitted a) = m a
  finish : m P.noSlots = 0
  allowed : ∀ a, m a > 0 → 0 < transition P.gates (m a) (emitted a)

structure Counts (T : Table B) (P : Opening B s.val) where
  n : ℕ
  result : Fin n → Record (s := s) P
  take : Fin n → Op x.H
  measure : (∀ l, Body.project (take l)) ∧ Pairwise (fun l k => take l * take k = 0)
  grid : ∀ l a, a < P.noSlots → ∀ j : Bin, 0 < j.2 →
    ∀ v, counter (T := T) s j a ((result l).emitted a j) (take l v)

variable (G : Smoother)
def openingDate (_Z : Sorted N A i h) (s : Live B) (a : ℕ) :=
  date (T.atKey s) (origin B.Y i R) a

def contribution (Z : Sorted N A i h) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (q : Selection) (a : ℕ) (t : ℝ) :=
  (r.emitted a).sum fun l n =>
    let ω := mass s.val l.2
    if measures q l.1 (R*ω) then n*ω*kernel G R (t-openingDate Z s a) else 0

def watthour (Z : Sorted N A i h) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (q : Selection) (t : ℝ) :=
  ∑ a ∈ Finset.range (T.atKey s).noSlots, contribution G Z s r q a t

structure Photo (G : Smoother) (Z : Sorted N A i h) where
  counts : ∀ s, Counts (T := T) (s := s) (T.atKey s)
  phase : Live B → Selection → ℝ → Op x.H
  aperture : Live B → Selection → ModeIndex → Set ℝ
  bands : ∀ s ∈ Z.settings, ∀ q i j,
    (i,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial →
    measures q i (R*mass s.val j) →
    tsupport (port (T.atKey s).d j 0) ⊆ _root_.interior (aperture s q i)
  mask : ∀ s ∈ Z.settings, ∀ q i,
    IsCompact (aperture s q i) ∧ aperture s q i ⊆ Set.Ioi 0 ∧
    ∀ j, (i,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial →
      ¬measures q i (R*mass s.val j) →
      Disjoint (tsupport (port (T.atKey s).d j 0)) (aperture s q i)
  physical : ∀ s ∈ Z.settings, ∀ q t,
    quadratic x ⌈R^5⌉₊
      (phForm (B := B) G R (t-openingDate Z s 0) (T.atKey s).d.list (aperture s q))
      (phase s q t)

end IdleLaw

end BH
end QG.ScalarModel
