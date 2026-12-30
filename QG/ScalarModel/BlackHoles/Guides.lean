import QG.ScalarModel.BlackHoles.Autonomous

/-! Volume V · Final radiation access by date, detunings and common-offset comparison on
one history. -/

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
namespace Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable (t : Schedule F d R s₀)

structure Receiver (L : Route t) (P : Tape) where
  fresh : t.Port → Fin (⌈Real.log R⌉₊+1) → Fin P.n
  distinct : Function.Injective (Function.uncurry fresh)
  old : P.Part
  split : (old : Set (Fin P.n)) = (Set.range (Function.uncurry fresh))ᶜ
  oldDates : ∀ j ∈ old, P.time j ≤ 120
  newDates : ∀ u r, P.time (fresh u r) = L.recv u/R^3
  arrival : ∀ u, portTime t u ≤ L.recv u
  units : ∀ u r, s₀+1 ≤ P.digits (fresh u r)
  G : t.Port → Fin (⌈Real.log R⌉₊+1) → ℝ → Wave
  basis : ∀ u q, Submodule.span ℂ (Set.range fun n => G u n q) = guideList L u q ∧
    (∀ m n, waveGram (G u m q) (G u n q) = if m = n then 1 else 0) ∧
    G u 0 q = detuned L u q 0
  free : ∀ u n q h k, G u n (q+h) k = cis (-(k-price t u)*h) * G u n q k

variable {t} {L : Route t} {P : Tape} (D : Receiver t L P)
def ageAt (y : ℝ) := max (loadTime R+2)
  (sSup (insert 0 {q | ∃ u : t.Port, q = L.recv u ∧ q/R^3 ≤ y}))

def units (x : P.String) (u : t.Port) := ∑ n, (x (D.fresh u n)).val

def letter (π : Path t) (x : P.String) :=
  ∀ u n, (x (D.fresh u n)).val = if n.val = 0 then (π u).val else 0

variable {A : Occupation B} {h : R ≥ A.first} {ε δ : ℝ} (a : Load A i h d s₀ ε δ)
structure GuideComparison (a : Load A i h d s₀ ε δ) (D : Receiver t L P)
    (z : Draw t) where
  K : Hilbert
  Y : Hilbert
  divide : Split P.H K Y
  env : ℕ → ℕ → K.E
  leftOver : ∀ s ≤ s₀, ∀ j < Driven.D d R s, ∀ u ≤ s₀, ∀ k < Driven.D d R u,
    ⟪env s j,env u k⟫_ℂ = if (s,j) = (u,k) then 1 else 0
  guide : Path t → Iso (Dits a.old) P.H
  old : ∀ π τ v w (T : Op P.H), ⟪guide π v,T (guide π w)⟫_ℂ =
    ⟪guide τ v,T (guide τ w)⟫_ℂ ∨ T ∉ P.algebra D.old
  counts : ∀ π v x, ¬letter D π x → ⟪ket x,guide π v⟫_ℂ = 0
  transfer : ℝ → Iso Letters Y
  coherent : ∀ ρ v, transfer ρ v =
    ∑ π : Path t,
      let s := prior t π (t.slots*t.rounds)
      ∑ j ∈ Finset.range (Driven.D d R s), ∑ r : Fin a.old,
        a.amplitudes t z v r π j ρ • divide.pair (guide π (ket r)) (env s j)

variable {a D} {z : Draw t} (I : GuideComparison a D z)
def GuideComparison.read (ρ : ℝ) := isometry (I.transfer ρ) ∘ I.divide.left.pull
def offsetAverage (ξ : Dial R) (A : Pull Letters P.H) :=
  IsChannel A ∧ ∀ u v X, ⟪u,A X v⟫_ℂ =
    ∫ ρ, (ξ.bump (ρ/width R))^2/width R * ⟪u,I.read ρ X v⟫_ℂ

/-- Free transport after delivery is removed in this read. Use only the
radiation register, excluding counter, clock, frame, loan and body. -/
structure Lines {E : Base x d R} (Y : Engine E) (D : Receiver t L P) where
  guides : Hilbert
  other : Hilbert
  system : Split guides other E.internal
  number : t.Port → Spectrum guides
  charge : Spectrum guides
  rem : Spectrum other
  price : ∀ q v a, E.charges.bounded (forward 1 q) (system.pair v a) =
    system.pair (charge.bounded (forward 1 q) v) (rem.bounded (forward 1 q) a)
  detector : ℝ → Channel guides P.H
  modes : t.Port → Wave → Unitary guides guides
  factors : ∀ q u,
    let axis := fun f => unitaryOp (modes u f)
    (∀ f g, MemLp f 2 volume → MemLp g 2 volume →
      axis f * axis g = cis (-(∫ k, conj (f k)*g k).im) • axis (f+g)) ∧
    (∀ f, MemLp f 2 volume → ∀ v,
      charge.bounded (forward 1 q) (modes u f v) =
        modes u (fun k => cis (-|k| * q)*f k) (charge.bounded (forward 1 q) v)) ∧
    ∀ T ∈ P.algebra (Finset.univ.image (D.fresh u)), (detector q).pull T ∈
      generated {A | ∃ f ∈ guideList L u q, A = axis f}

variable {E : Base x d R} {Y : Engine E} (G : Lines Y D)
def Lines.deliver (q : ℝ) :=
  Y.stock ∘ G.system.left.pull ∘ (G.detector q).pull
def Lines.reached (U : Iso Letters x.H) (q : ℝ) :=
  isometry ((Y.atTime q).comp U) ∘ G.deliver q
def Lines.priceAt (q : ℝ) (v : x.H.E) (m δ : ℝ) :=
  Body.vectorRms (Y.stock ∘ G.system.left.pull) G.charge (Y.atTime q v) m δ
end Driven

end BH
end QG.ScalarModel
