import QG.ScalarModel.PilotSignals

/-! Volume III · Collection with actual reached states and recorded pilot, open-loop
reserved slots and masks. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open Null Shares
variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Stations.Prior e χ b H}
variable {L C : ℝ} {k : Scale N} {C₅ : Encoder}

/-- Purify all unused systems of a channel, including the decoder's syndrome.
Normal outputs must decouple from the input, with one state for all inputs. -/
def fullReturn {A : Hilbert} (Φ : Pull A A) (δ : ℝ) : Prop :=
  BellError Φ δ ∧ ∃ (K B : Hilbert) (J : Split A K B) (U : Iso A B),
    Φ = isometry U ∘ J.left.pull ∧
    (∃ σ : State K, ∃ Λ, Fresh J σ Λ ∧ ErrorLE (isometry U) Λ δ) ∧
    PrivateAccess (isometry U ∘ J.right.pull) Set.univ δ

def restrictedError {A B : Hilbert} (Φ Ψ : Pull A B) (M : Algebra B) (δ : ℝ) :=
  IsChannel Φ ∧ IsChannel Ψ ∧
    ∀ n (ρ : Density (Idle A (Fin n))) (U : Fin n → Fin n → Op B),
      (∀ i j, U i j ∈ M) → matrixBound U →
        ‖∑ i, ∑ j, block ρ i j (Φ (U i j) - Ψ (U i j))‖ ≤ δ

namespace Stations
abbrev Group (k : Scale N) := Fin k.s × Fin 5 × Fin k.rows
def inMask (k : Scale N) (M : Mask) (i : k.Ports) := i.2.2 ∈ M

def reserved (A : Slots P k) (t : Record → Group k → ℝ) (σ : ℝ) (T : PilotPlan w P N L C) :=
  b*k.s/(C*(N:ℝ)^3) ≤ 2*σ ∧ 2*σ ≤ C*b*k.s/(N:ℝ)^3 ∧
  ∀ r ∈ T.records, (∀ i, T.finish < t r i - σ ∧ t r i + σ < P.time ∧
      |t r i - A.date i.2.2| ≤ C*b/N) ∧
    Pairwise (fun i j => 2*σ ≤ |t r i - t r j|)

def collecting (A : Slots P k) (S : History → Tangent) (T : PilotPlan w P N L C)
    (R : Apparatus x) (ports : Columns R.equipment (RegisterIndex k))
    (t : Record → Group k → ℝ) (V : Record → Group k → Op R.H) :=
  ∀ r ∈ T.records, ∀ i : Group k, ∃ F,
    uses w S P A (T.estimate r) L (t r i) F ∧
    exchangeCut R F ports (groupAt k i.1 (some i.2)) (i.1,some i.2)
      ⌊C*k.cols⌋₊ (V r i)

def startReady (R : Apparatus x) (ports : Columns R.equipment (RegisterIndex k))
    (ρ : State R.equipment) :=
  ∃ v : ports.rem.E, ‖v‖ = 1 ∧
    ∀ B, ρ.read B = ev (ports.V (0,fun _ => true) v) B

def authorizedSwitch {A : Hilbert} (c : Constants) (T : PilotPlan w P N L C)
    (t : Record → Group k → ℝ) (σ : ℝ) (h : ℝ → ℝ)
    (V : Record → Group k → Op A) (M : Mask) (r : Record) (u : ℝ) :=
  ∑ i : Group k, if i.2.1 ∈ M ∧ r ∉ T.miss then
    envelope c L (t r i) σ h (1+V r i) u else 0

/-- All programs in a mask family use one pilot. Missing stations retain
vacant registers, and old writing registers never serve as receiving inputs. -/
structure Reader (w : Field x) (S : History → Tangent) (A : Slots P k)
    (T : PilotPlan w P N L C) where
  lab : Apparatus x
  ports : Columns lab.equipment (RegisterIndex k)
  stock : State lab.equipment
  initial : startReady lab ports stock
  init : Pull x.H lab.H
  supply : Fresh lab.split stock init
  σ : ℝ
  h : ℝ → ℝ
  pulseLaw : pulse h σ
  date : Record → Group k → ℝ
  place : reserved A date σ T
  V : Record → Group k → Op lab.H
  setup : collecting A S T lab ports date V
  U : Mask → Record → ℝ → Unitary lab.H lab.H
  evolve : ∀ M r, r ∈ T.records →
    Evolved lab (authorizedSwitch c T date σ h V M r) (L*T.finish) (L*P.time) (U M r)
  output : Hilbert
  record : Split (Register (↥T.records)) lab.equipment output
  blockRead : Op output → (↥T.records) → Op lab.equipment
  blockSpec : ∀ B r u v, ⟪u, blockRead B r v⟫_ℂ =
    ⟪record.pair (ket r) u, B (record.pair (ket r) v)⟫_ℂ
  collect : Mask → Channel x.H output
  read : ∀ M B, (collect M).pull B = ∑ r : ↥T.records, oneKraus (T.outcome r.val)
    (init (pullOp (U M r.val (L*P.time)) (lab.split.right.pull
      (blockRead B r))))
  decoded : Mask → Channel output k.Message

variable {A : Slots P k} {T : PilotPlan w P N L C} {E : Code k C₅} {θ : P.box}
variable (D : Reader w S A T) (W : Writer w S P A E θ L C)

/-- The restrictions in the common-record test use actual oscillator
and flag entries, including the record block. -/
def memoryAlgebra (M : Mask) : Algebra D.output :=
  let truncate := fun (a : k.Ports → ℕ) i => if inMask k M i then a i else 0
  let flags := fun (y : Key k → Bool) (j : Key k) =>
    if ∃ i ∈ M, ∃ r, j.2 = some (i,r) then y j else true
  generated ((Set.range D.record.left.pull) ∪ D.record.right.pull '' {B |
    ∃ F : RegisterIndex k → RegisterIndex k → ℂ, ∀ a b y z u v,
      ⟪D.ports.V (a,y) u, B (D.ports.V (b,z) v)⟫_ℂ =
        if (∀ i, ¬inMask k M i → a i = b i) ∧
            (∀ j, (∀ i ∈ M, ∀ r, j.2 ≠ some (i,r)) → y j = z j) then
          F (truncate a,flags y) (truncate b,flags z) * ⟪u,v⟫_ℂ else 0})

def atPilot (T : PilotPlan w P N L C) (W : Writer w S P A E θ L C) := W.fieldMap ∘ waitMap x (L*(T.ready-3*W.σ))
def received (M : Mask) := atPilot T W ∘ (D.collect M).pull

def ReceiverCost : Prop :=
  let work := C*c.hbar*(N:ℝ)^4/(L*b)
  let base := stateMean W.field x.D.energy
  MeanBound D.stock D.lab.A work ∧
    ∀ M, T.disk ∈ M → ∀ ρ : State k.Message, ∀ t ∈ Set.Icc (L*T.finish) (L*P.time),
      ∃ σ : Record → State D.lab.H,
        let branch := fun r => atPilot T W ∘ oneKraus (T.outcome r) ∘
          D.init ∘ pullOp (D.U M r t)
        let weight := fun r => (ρ.read (branch r 1)).re
        (∀ r ∈ T.records, ∀ B, ρ.read (branch r B) = weight r • (σ r).read B) ∧
        (∑ r ∈ T.records, weight r *
          |((σ r).read (authorizedSwitch c T D.date D.σ D.h D.V M r t)).re|) ≤ work ∧
        ∃ τ, (∀ B, τ.read B = ∑ r ∈ T.records, weight r • (σ r).read B) ∧
          TotalPrice D.lab τ (base + work)

def OnTrial (δ : ℝ) :=
  3*W.σ ≤ T.ready ∧ T.total ∧ W.price ∧ ReceiverCost D W ∧
  (∀ ρ, ∃ σ, Reduced (atPilot T W) ρ σ ∧
    (∑ r ∈ T.records, if r ∈ T.miss then T.probability σ r else 0) ≤ δ) ∧
  ∀ M : Mask, T.disk ∈ M →
    let Φ := received D W M
    (3 ≤ M.card → fullReturn (Φ ∘ (D.decoded M).pull) δ) ∧
    (M.card ≤ 2 → PrivateAccess Φ Set.univ δ) ∧
    (T.disk = 2 → M = threeA ∨ M = threeB →
      restrictedError Φ (received D W five) (memoryAlgebra D M) (C*(N:ℝ)^(-3/2:ℝ)))

def MarkAccess (W : Writer w S P A E θ L C) (δ : ℝ) :=
  ∀ t ∈ Set.Icc (3*W.σ) P.time, ∀ M : Mask,
    let algebra := generated (W.lab.split.left.pull '' patchAt w S P θ L t M)
    let Φ := W.readAt t
    (3 ≤ M.card → ThreeRecovery Φ algebra δ) ∧
    (M.card ≤ 2 → PrivateAccess Φ algebra δ)

end Stations
end QG.ScalarModel
