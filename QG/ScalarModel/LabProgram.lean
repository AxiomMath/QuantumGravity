import QG.ScalarModel.LabGeometry

/-! Volume III · Two timetables, fresh supply, reversible load on nonempty rails and the
exact copied record. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
abbrev Letter := Fin 4 × Fin 4
abbrev Flag := Option Letter
abbrev Report := Option (Flag × Flag)
abbrev Bits := Bool → Bool → ℕ

inductive Trial where
  | long | sender | receiver | writer
  deriving DecidableEq
inductive Use where
  | entry | first | second
  deriving DecidableEq

structure Program where
  through : Bool
  early : Bool
  trial : Trial
  coherent : Bool
  basis : Bool → Fin 3
  writer : Bool
  accept : Bool
  deriving DecidableEq

def link (S : ℝ) (n : ℕ) := S/n
def cell (S : ℝ) (n : ℕ) := link S n / 10
def window (S : ℝ) (n : ℕ) := cell S n / 100
def guard (s : Program) (S : ℝ) :=
  if s.trial = .sender then 0 else if s.early then S/2 else 2*S
def offer (s : Program) (S : ℝ) (n : ℕ) :=
  match s.trial with
  | .sender | .long => 0
  | .writer => guard s S - 2*link S n
  | .receiver => guard s S

def slot (s : Program) (S : ℝ) (n r : ℕ) : ℝ × ℝ :=
  let a := link S n
  if s.through then (((r:ℝ)-1/2)*a/4,a/8) else ((2*r-1)*a,a/4)

def delivery (s : Program) (S : ℝ) (n : ℕ) :=
  (guard s S - link S n/4, link S n/16)
def gate (s : Program) (S : ℝ) (n : ℕ) (again : Bool) :=
  (guard s S + (if again then 6 else 2)*cell S n, cell S n/2)
def terminal (s : Program) (S : ℝ) (n : ℕ) (k : Use) :=
  guard s S + (match k with | .entry => 1 | .first => 4 | .second => 8) * cell S n
def sourcePoint (s : Program) (S : ℝ) (n : ℕ) :=
  match s.trial with
  | .long | .sender => (0 : Space3)
  | .receiver => S • axis 2
  | .writer => S • axis 2 + link S n • axis 0
def readPoint (s : Program) (S : ℝ) := if s.trial = .sender then 0 else S • axis 2

def reached (s : Program) : Bool := s.trial != .long || s.through || !s.early

def decoderVector (a : Fin 3) (l : Fin 4) (i : Fin 4) : ℂ :=
  if a = 0 ∨ l = 0 ∨ l = 3 then if l = i then 1 else 0
  else if i = 1 then (Real.sqrt 2 : ℂ)⁻¹
  else if i = 2 then (if l = 1 then 1 else -1) *
    (if a = 1 then 1 else Complex.I) / Real.sqrt 2
  else 0

def basisWord (s : Program) (a : Letter) : (Register Letter).E :=
  ∑ i : Letter, (decoderVector (s.basis false) a.1 i.1 *
    decoderVector (s.basis true) a.2 i.2) • ket i

def recorded (k : Use) (l : Letter) : Report :=
  some (some l, if k = .second then some l else none)

def idealWord (s : Program) (k : Use) (B : Op (Register Report)) : Op (Register Letter) :=
  if ¬s.writer ∧ k ≠ .entry then ev (ket (some (none,none))) B • 1
  else if s.coherent ∨ k = .entry then
    ∑ i, ∑ j, ⟪ket (recorded .first i), B (ket (recorded .first j))⟫_ℂ • mu i j
  else ∑ l, ev (ket (recorded k l)) B • outer (basisWord s l) (basisWord s l)

def ideal (s : Program) (k : Use) (B : Op (Register Report)) : Op (Register Letter) :=
  if s.accept ∧ reached s then idealWord s k B
  else ev (ket (0,0)) (idealWord s k B) • 1

def allowed : Set (State (Register Letter)) :=
  {ρ | ρ.read (∑ l : Letter, if l.1 < 3 ∧ l.2 < 3 then diag l else 0) = 1 ∨
    ∃ l, SameState ρ (stateAt l)}

def digit (a : Fin 4) (b : Bool) : ℕ :=
  if b then a.val / 2 else a.val % 2

def bits (l : Letter) (tensor rail : Bool) := digit (if tensor then l.2 else l.1) rail

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

abbrev Rails (ι : Type) := Bool → Bool → ι
abbrev Writers (ι : Type) := Bool → Bool → Fin 4 → ι

def pressed (I : Rails ι) (l : Letter) (a : ι → ℕ) (i : ι) :=
  if h : ∃ j k, I j k = i then
    2 * a i + bits l h.choose h.choose_spec.choose
  else a i

def live (I : Rails ι) := Function.Injective (Function.uncurry I)

def values (I : Rails ι) (a : ι → ℕ) (t : Bool) : ℕ := a (I t false) + 2*a (I t true)

def quantumRead (I : Rails ι) (a : ι → ℕ) : Report :=
  if h : ∀ t b, a (I t b) < 2 then
    some (some (⟨values I a false, by unfold values; have := h false false; have := h false true; omega⟩,
      ⟨values I a true, by unfold values; have := h true false; have := h true true; omega⟩), none)
  else none

def writerValue (I : Writers ι) (a : ι → ℕ) (t : Bool) (l : Letter) : Prop :=
  ∀ b i, a (I t b i) = if i = (if b then l.2 else l.1) then 1 else 0

def writerRead (I : Writers ι) (a : ι → ℕ) : Report :=
  if (∀ t b i, a (I t b i) = 0) then some (none,none)
  else if h : ∃ u, writerValue I a false u then
    if (∀ b i, a (I true b i) = 0) then some (some h.choose,none)
    else if k : ∃ v, writerValue I a true v then some (some h.choose,some k.choose)
    else none
  else none

def Terminal (T : OscFrame w ι) (I : Rails ι) (W : Writers ι)
    (quantum : Bool) (D : Channel x.H (Register Report)) : Prop :=
  let R := if quantum then quantumRead I else writerRead W
  ∀ a b u v B,
    let keep := if quantum ∧ R a ≠ none ∧ R b ≠ none then
      ∀ i, i ∉ Set.range (Function.uncurry I) → a i = b i
    else a = b
    ⟪T.V a u, D.pull B (T.V b v)⟫_ℂ =
      if keep then ⟪ket (R a), B (ket (R b))⟫_ℂ * ⟪u,v⟫_ℂ else 0

structure Opening (T : OscFrame w ι) where
  joint : Hilbert
  split : Split x.H (Register Flag) joint
  supply : Supply Letter x.H joint
  input : Rails ι
  distinct : live input
  pilots : Set ι
  spare : Disjoint pilots (Set.range (Function.uncurry input))
  accept : Op x.H
  reject : Op x.H
  control : accept ∈ T.axes pilots ∧ reject ∈ T.axes pilots ∧
    accept.adjoint*accept + reject.adjoint*reject = 1
  write : Letter → Iso x.H x.H
  double : ∀ l a v, write l (T.V a v) = T.V (pressed input l a) v
  branches : ∀ l v, supply.enter l v =
    split.pair (write l (accept v)) (ket none) + split.pair (reject v) (ket (some l))

def Opening.fails {T : OscFrame w ι} (o : Opening T) (s : Program) (ε : ℝ) : Prop :=
  ∃ P, T.check {a | ∀ i j, a (o.input i j) = 0} P ∧
    let bad := if s.accept then o.reject else o.accept
    1 - probability o.supply.stock P + probability o.supply.stock (bad.adjoint*bad) ≤ ε

def Opening.actual {T : OscFrame w ι} (o : Opening T)
    (D : Channel x.H (Register Report)) (dt : ℝ) : Pull (Register Letter) (Register Report) :=
  o.supply.output.pull ∘ o.split.left.pull ∘ waitMap x (dt*c.length) ∘ D.pull

def Opening.localOutput {T : OscFrame w ι} (o : Opening T) (dt : ℝ) :
    Pull (Register Letter) x.H :=
  o.supply.output.pull ∘ o.split.left.pull ∘ waitMap x (dt*c.length)

def Opening.flags {T : OscFrame w ι} (o : Opening T) (s : Program) (k : Use)
    (D : Channel x.H (Register Report)) (dt ε : ℝ) : Prop :=
  ∃ (B : Hilbert) (R : Split (Register Report) (Register Flag) B)
    (Φ Ψ : Pull (Register Letter) B),
    FullFlags o.supply o.split R (waitMap x (dt*c.length) ∘ D.pull) Φ ∧
    (∀ M A, Ψ (R.left.pull M * R.right.pull A) =
      if s.accept then ev (ket none) A • ideal s k M
      else ev (ket (0,0)) (idealWord s k M) •
        ∑ i, ∑ j, ⟪ket (some i), A (ket (some j))⟫_ℂ • mu i j) ∧
    ErrorLE Φ Ψ ε allowed

end Lab
end QG.ScalarModel
