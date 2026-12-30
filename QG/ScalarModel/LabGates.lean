import QG.ScalarModel.LabPilots

/-! Volume III · Axes and copy. Ordinary comparison oscillators, two-level swaps,
conditional one-hot writes and their repeat before a terminal read. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

/-- The same coordinates on the unsheared comparator. -/
structure Ordinary (A : OscFrame w ι) extends Columns x.H (ι → ℕ) where
  ladder : ∀ i a v,
    let plus := Real.sqrt ((a i : ℝ)+1) • V (changeNumber a i (a i+1)) v
    let minus := Real.sqrt (a i) • V (changeNumber a i (a i-1)) v
    Graph (w.freeΦ (A.q i)).operator (V a v) ((Real.sqrt 2)⁻¹ • (plus+minus)) ∧
    Graph (w.freeΦ (A.p i)).operator (V a v) ((Complex.I / Real.sqrt 2) • (plus-minus))

abbrev OnePair (ι : Type) := Bool → ι
abbrev Row (ι : Type) := Fin 4 → ι

def code (I : OnePair ι) (a : ι → ℕ) :=
  a (I false) < 2 ∧ a (I true) < 2

def exchangeBit (a : ι → ℕ) (l r : ι) (i : ι) :=
  if i = l then a r else if i = r then a l else a i

def exchangeOne (I J : OnePair ι) (a : ι → ℕ) :=
  if code I a ∧ code J a then
    let b := exchangeBit a (I false) (J false)
    exchangeBit b (I true) (J true)
  else a

def setLetter (I : OnePair ι) (a : ι → ℕ) (l : Fin 4) (k : ι) :=
  if k = I false then digit l false else if k = I true then digit l true else a k

def ready (I : Row ι) (a : ι → ℕ) := ∀ i, a (I i) = 0
def tokenAt (I : Row ι) (a : ι → ℕ) (k : Fin 4) :=
  ∀ i, a (I i) = if i = k then 1 else 0

def toggle (I : Row ι) (k : Fin 4) (a : ι → ℕ) :=
  if ready I a then Function.update a (I k) 1 else
    if tokenAt I a k then Function.update a (I k) 0 else a

def duplicate (I J : Row ι) (a : ι → ℕ) :=
  if h : ∃ k, tokenAt I a k then toggle J h.choose a else a

variable {A : OscFrame w ι} (D : Ordinary A)

def pointer (b : Fin 3) (I : OnePair ι) (J : Row ι) (a : ι → ℕ) (v : D.rem.E) :=
  if h : code I a then
    let l : Fin 4 := ⟨a (I false)+2*a (I true), by obtain ⟨_,_⟩ := h; omega⟩
    ∑ k, ∑ r, (decoderVector b k r * conj (decoderVector b k l)) •
      D.V (toggle J k (setLetter I a r)) v
  else D.V (toggle J 3 a) v

inductive Step (ι : Type) where
  | transfer (I J : Rails ι)
  | detect (b : Bool → Fin 3) (I : Rails ι) (J : Writers ι)
  | copy (J : Writers ι)

def does (V : Unitary x.H x.H) : Step ι → Prop
  | .transfer I J => ∀ a v, V (D.V a v) =
      D.V (exchangeOne (I true) (J true) (exchangeOne (I false) (J false) a)) v
  | .detect b I J => ∃ U : Bool → Unitary x.H x.H, V = (U false).trans (U true) ∧
      ∀ s a v, U s (D.V a v) = pointer D (b s) (I s) (J false s) a v
  | .copy J => ∀ a v, V (D.V a v) =
      D.V (duplicate (J false true) (J true true)
        (duplicate (J false false) (J true false) a)) v

structure Wiring (ι : Type) where
  origin : Program → Rails ι
  chain : ℕ → Rails ι
  stage : Program → Rails ι
  port : Program → Use → Rails ι
  memories : Program → Writers ι

variable (R : Wiring ι)

def joins (s : Program) (n : ℕ) :=
  (match s.trial with
  | .long => R.origin s = R.chain 0 ∧ R.stage s = R.chain n
  | .writer => live (R.stage s)
  | _ => R.origin s = R.port s .entry) ∧
  (∀ k, live (R.port s k)) ∧
  Function.Injective (fun t : Bool × Bool × Fin 4 => R.memories s t.1 t.2.1 t.2.2) ∧
  (∀ k, Disjoint (Set.range (Function.uncurry (R.port s k)))
    (Set.range (fun t : Bool × Bool × Fin 4 => R.memories s t.1 t.2.1 t.2.2))) ∧
  (s.coherent → Pairwise fun a b => Disjoint (Set.range (Function.uncurry (R.port s a)))
    (Set.range (Function.uncurry (R.port s b))))

def program (s : Program) (n : ℕ) : List (Step ι) :=
  let hops := match s.trial with
    | .long => List.ofFn (fun i : Fin n => Step.transfer (R.chain i) (R.chain (i.val+1)))
    | .writer => [.transfer (R.origin s) (R.stage s)]
    | _ => []
  let land := if s.trial = .long ∨ s.trial = .writer then
    [Step.transfer (R.stage s) (R.port s .entry)] else []
  let writes := if ¬s.writer then [] else if s.coherent then
      [Step.transfer (R.port s .entry) (R.port s .first),
       Step.transfer (R.port s .first) (R.port s .second)]
    else [Step.detect s.basis (R.port s .entry) (R.memories s), Step.copy (R.memories s)]
  hops ++ land ++ writes

theorem offCode (I J : OnePair ι) (a : ι → ℕ) (h : ¬code I a) :
    exchangeOne I J a = a := by simp [exchangeOne,h]

theorem earlyDelivery (b : Bool) :
    reached ⟨b, true, .long, true, fun _ => 0, true, true⟩ = b := by
  cases b <;> rfl

theorem basisAllowed (i : Letter) : stateAt i ∈ allowed :=
  Or.inr ⟨i,fun _ => rfl⟩

end Lab

end QG.ScalarModel
