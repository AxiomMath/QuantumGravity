import QG.ScalarModel.BlackHoles.Partners

/-! Volume V · One incoming comparison in continuous coordinates, one physical collection
and one sorted tape for all emission cuts. -/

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

variable {s : Live B}
def opened (_N : Link D L) (A : Occupation B) (i : Bool) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) :=
  let j := s.val.1
  let y := D.sine j (late D A i h j t v)
  (D.sigma j).P ({s.val} ×ˢ Set.univ) (L.positive j y)

def idealExit (N : Link D L) (A : Occupation B) (i : Bool) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) (q : Four) (g g' : Mat3) :=
  let P := T.atKey s
  ∑ j, P.join.joint.pair ((N.source s).old (t-q.1,q.2) j (opened N A i h s t v))
     (P.walk.out (seed (P := P) g g' j))

structure Sorted (N : Link D L) (A : Occupation B) (i : Bool) (h : R ≥ A.first) where
  col : ℝ
  ready : 0 < col
  K : Hilbert
  state : Iso Letters K
  settings : Finset (Live B)
  active : ∀ s ∈ settings, activeKey B s.val ∧ BH.active R s.val.1 ∧
    date (T.atKey s) (origin B.Y i R) (T.atKey s).noSlots + 2*R^(5/2:ℝ) ≤ col
  seen : Live B → Op K
  setting : (∀ s, Body.project (seen s)) ∧ Pairwise (fun s t => seen s * seen t = 0)
  view : ∀ s, Four → Mat3 → Mat3 → Between K (T.atKey s).join.total
  norm : ∀ s v, ‖seen s v‖^2 =
    ∫ q, ∫ g, ∫ h, ‖view s q g h v‖^2
      ∂(T.atKey s).frame.μ ∂(T.atKey s).frame.μ ∂volume
  leg : Live B → Bool → Channel K x.H
  onLeg : ∀ s l U, Commute (seen s) ((leg s l).pull U) ∧
    ∀ v, ∀ᵐ q ∂volume, ∀ᵐ g ∂(T.atKey s).frame.μ, ∀ᵐ h ∂(T.atKey s).frame.μ,
      let P := (T.atKey s).join.joint
      view s q g h ((leg s l).pull U v) =
        (if l then P.right.pull U else P.left.pull U) (view s q g h v)
  clock : Spectral K Four
  restore : ∀ U, MeasurableSet U → ∀ s v,
    ∀ᵐ q ∂volume, ∀ᵐ g ∂(T.atKey s).frame.μ, ∀ᵐ h ∂(T.atKey s).frame.μ,
      view s q g h (clock.P U v) = if q ∈ U then view s q g h v else 0
  raw : Hilbert
  split : Split x.H K raw
  collect : Channel x.H raw
  width : ℝ
  access : Accessible (shell x (R^2) (width*R^3)) (collect.pull ∘ split.right.pull) ∧
    ∀ U ∈ commutant (shell x (R^2) (width*R^3)), collect.pull (split.left.pull U) = U
  tape : Tape
  Y : Readout tape
  order : Channel K tape.H
  lastOld : Fin tape.n
  release : Live B → ℕ → Fin tape.n
  placement : ∀ s ∈ settings, ∀ k < (T.atKey s).noSlots,
    lastOld < release s k ∧
    tape.time (release s k) = date (T.atKey s) (origin B.Y i R) (k+1)/R^3
  disjoint : ∀ s ∈ settings, ∀ t ∈ settings, ∀ k < (T.atKey s).noSlots,
    ∀ l < (T.atKey t).noSlots, release s k = release t l → s=t ∧ k=l
  pass : ∀ U, Y.record.pull U =
    isometry (actualAt A i h col) (collect.pull (split.right.pull (order.pull U)))
  blank : VacuumRestriction x (collect.pull ∘ split.right.pull ∘ order.pull) Y.blank

variable (Z : Sorted N A i h)
def Sorted.branch (s : Live B) (v : Letters.E) := Z.seen s (Z.state v)
def Sorted.weight (s : Live B) (v : Letters.E) := ‖Z.branch s v‖^2
def Sorted.mean (s : Live B) (v : Letters.E) (k : Bool) (M : Op x.H) :=
  (ev (Z.branch s v) ((Z.leg s k).pull M)).re

def oneCollection (ε δ C : ℝ) :=
  Z.width ≤ C ∧ |Z.col/R^3-extinction B.pair F i| ≤ ε ∧
  Real.log (Fintype.card Z.tape.String) ≤ R^C ∧
  Z.tape.time Z.lastOld ∈ Set.Ico (sourceEnd B.pair i-ε) (sourceEnd B.pair i) ∧
  Z.Y.last ≤ Z.col/R^3 ∧
  (∃ σ : State x.H, (∀ U, σ.read U = ev x.o U) ∧
    ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull ∘ Z.split.left.pull)
      (constantMap Letters σ) δ) ∧
  ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull ∘ Z.split.right.pull)
    (isometry Z.state) δ ∧
  (∃ v, EntropyRead Z.Y.blank v ∧ v ≤ δ) ∧
  ∀ v, ‖v‖ = 1 → 1-δ ≤ ∑ s ∈ Z.settings, Z.weight s v ∧
    (∑ s ∈ Z.settings, ∫ q, ∫ g, ∫ g',
       ‖Z.view s q g g' (Z.state v)-idealExit N A i h s Z.col v q g g'‖^2
         ∂(T.atKey s).frame.μ ∂(T.atKey s).frame.μ ∂volume) ≤ δ^2

end IdleLaw

end BH
end QG.ScalarModel
