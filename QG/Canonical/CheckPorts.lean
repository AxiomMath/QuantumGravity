import QG.Canonical.Passage

/-! Volume III · A single fresh offer, including onto a record. Direct and transverse loads
are alternative openings on the same preset. Standby uses the first primary link and site
one. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace
namespace QG.Canonical.Timing
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {β : Type} [Fintype β]

def Check.local (z : Check) :=
  (z.site.trial = .sender ∨ z.site.trial = .receiver) ∧
    match z.port with
    | .record _ => z.site.coherent = false
    | .memory _ => z.site.coherent = true
    | .standby => z.site.trial = .sender ∧ z.site.through = false
    | .paired => True

def Check.whenRead (z : Check) (S : ℝ) (n : ℕ) (k : Use) :=
  if z.port = .standby then link S n + 2 * cell S n else terminal z.site S n k

def Check.whenOffered (z : Check) (S : ℝ) (n : ℕ) (direct : Bool) :=
  let a := link S n
  let d := cell S n
  let t := guard z.site S
  match z.port with
  | .standby => if direct then a + 1.6*d else a - 2*d
  | .paired => if direct then t else t - 2*a
  | .record second | .memory second => t + (if second then 7 else 3)*d

def Check.centre (z : Check) (S : ℝ) (n : ℕ) (direct : Bool) :=
  match z.port with
  | .standby => if direct then link S n • axis 2 else 0
  | .paired => readPoint z.site S + if direct then 0 else link S n • axis 0
  | _ => readPoint z.site S

/-- A disabled operation contributes no term to the drive. On a
direct memory or record test the first writing operation is idle. -/
def Check.steps (z : Check) (R : Wiring ι) (side : Rails ι) (S : ℝ) (n : ℕ) :
    List (Step ι × (ℝ × ℝ)) :=
  let s := z.site
  let M := R.port s
  let B := R.memories s
  let first := if s.coherent then Step.transfer (M .entry) (M .first)
    else Step.detect s.basis (M .entry) B
  let second := if s.coherent then Step.transfer (M .first) (M .second) else Step.copy B
  let use := if z.second then [(second, gate s S n true)] else []
  match z.port with
  | .standby => List.ofFn (fun i : Fin n =>
      (Step.transfer (R.chain i) (R.chain (i.val+1)), slot s S n (i.val+1)))
  | .paired =>
    [(Step.transfer side (R.stage s), (guard s S-link S n, link S n/4)),
     (Step.transfer (R.stage s) (M .entry), delivery s S n)] ++
       (if s.writer then [(first, gate s S n false)] else []) ++ use
  | .record last | .memory last => if last then [] else use

omit [Fintype ι] in
theorem Check.occupied (z : Check) (R : Wiring ι) (side : Rails ι) (S : ℝ) (n : ℕ)
    (h : z.port = .paired) (on : z.site.writer) (off : z.second = false) :
    (z.steps R side S n).map Prod.snd =
      [(guard z.site S-link S n,link S n/4),delivery z.site S n,gate z.site S n false] := by
  simp [steps,h,on,off]

def recordAddresses (W : Writers ι) (last : Bool) := Set.range (Function.uncurry (W last))

def recordDigit (b : Bool) (i : Fin 4) : Lab.Flag → ℕ
  | none => 0
  | some l => if i = (if b then l.2 else l.1) then 1 else 0

/-- Load a whole word or ready into the specified TT slots, retaining
all old occupations in the quotient by two. -/
def loadRecord (W : Writers ι) (last : Bool) (u : Lab.Flag) (a : ι → ℕ) (i : ι) :=
  if h : i ∈ recordAddresses W last then
    2 * a i + recordDigit h.choose.1 h.choose.2 u
  else a i

omit [Fintype ι] in
theorem loadRecord_old (W : Writers ι) (last : Bool) (u : Lab.Flag) (a : ι → ℕ)
    (i : ι) (hi : i ∈ recordAddresses W last) :
    loadRecord W last u a i / 2 = a i := by
  rw [loadRecord, dite_eq_left hi]
  cases u with
  | none => simp [recordDigit]
  | some l => simp only [recordDigit]; split_ifs <;> omega

def recordAt (W : Writers ι) (last : Bool) (a : ι → ℕ) : Option Lab.Flag :=
  if ∀ b, ready (W last b) a then some none
  else if h : ∃ u, writerValue W a last u then some (some h.choose)
  else none

def readPair (W : Writers ι) (a : ι → ℕ) : Report := do
  let first ← recordAt W false a
  let last ← recordAt W true a
  return (first,last)

def records (A : OscFrame w ι) (W : Writers ι) (D : Channel x.H (Register Report)) :=
  ∀ a b u v B, ⟪A.V a u, D.pull B (A.V b v)⟫_ℂ =
    if a = b then ev (ket (readPair W a)) B * ⟪u,v⟫_ℂ else 0

def fromRecord (last copy : Bool) (B : Op (Register Report)) : Op (Register Lab.Flag) :=
  ∑ l : Lab.Flag, ev (ket (some (if last then (none,l) else (l,if copy then l else none)))) B • diag l

def fromWord (R : Lab.Letter → Report) (B : Op (Register Report)) : Op (Register Lab.Letter) :=
  ∑ i, ∑ j, ⟪ket (R i), B (ket (R j))⟫_ℂ • mu i j

def oneWord := fromWord (recorded .first)

def blankWord (B : Op (Register Report)) : Op (Register Lab.Letter) :=
  ev (ket (recorded .first (0,0))) B • 1

def wanted (s : Program) (second : Bool) (k : Use) : Pull (Register Lab.Letter) (Register Report) :=
  if k = .entry then oneWord
  else if s.coherent then
    if s.writer && (k == .first || second) then oneWord else blankWord
  else idealWord s (if k = .second ∧ ¬second then .first else k)

theorem firstHeld (s : Program) (h : s.coherent = false) :
    wanted s false .second = idealWord s .first := by simp [wanted,h]

/-- The flag output is retained on both branches of an offer.
The address and the complete old occupation appear in the load law. -/
structure Fresh (A : OscFrame w ι) (press : β → (ι → ℕ) → ι → ℕ) where
  joint : Hilbert
  split : Split x.H (Register (Option β)) joint
  supply : Supply β x.H joint
  accept : Op x.H
  reject : Op x.H
  write : β → Iso x.H x.H
  doubles : ∀ i a v, write i (A.V a v) = A.V (press i a) v
  offer : ∀ i v, supply.enter i v = split.pair (write i (accept v)) (ket none) +
    split.pair (reject v) (ket (some i))

variable {press : β → (ι → ℕ) → ι → ℕ} (o : Fresh A press)

def Fresh.control {L : Pilot ι} (D : Dials A L) (n : ℕ) (S t : ℝ) (tag : ℤ) :=
  ∃ α : Values → ℝ, (∀ k : ℕ, ContDiff ℝ k α) ∧
    (∀ y, α y ∈ Set.Icc 0 (Real.pi/2) ∧
      (passes n y (targetRow S tag (fun _ => 1) t) 1 → α y = Real.pi/2) ∧
      (¬passes n y (targetRow S tag (fun _ => 1) t) 2 → α y = 0)) ∧
    o.accept = D.joint.bounded (fun y => ↑(Real.sin (α y)) : Values → ℂ) ∧
    o.reject = D.joint.bounded (fun y => ↑(Real.cos (α y)) : Values → ℂ)

def Fresh.output (dt : ℝ) : Pull (Register β) x.H :=
  o.supply.output.pull ∘ o.split.left.pull ∘ waitMap x (c.length*dt)

def Fresh.checked (accepted : Bool) (zero : β) (D : Channel x.H (Register Report))
    (ideal : Pull (Register β) (Register Report)) (dt δ : ℝ)
    (inputs : Set (State (Register β))) :=
  ∃ (K : Hilbert) (R : Split (Register Report) (Register (Option β)) K)
    (Φ Ψ : Pull (Register β) K),
    FullFlags o.supply o.split R (waitMap x (c.length*dt) ∘ D.pull) Φ ∧
    (∀ M F, Ψ (R.left.pull M * R.right.pull F) =
      if accepted then ev (ket none) F • ideal M
      else ev (ket zero) (ideal M) •
        ∑ i, ∑ j, ⟪ket (some i), F (ket (some j))⟫_ℂ • mu i j) ∧
    ErrorLE Φ Ψ δ inputs

end QG.Canonical.Timing
