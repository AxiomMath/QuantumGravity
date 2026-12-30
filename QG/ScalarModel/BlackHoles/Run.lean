import QG.ScalarModel.BlackHoles.Relays

/-! Volume V · Entire occupied column before the draw, the attained record and its actual
restriction at each guard. -/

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
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {z : Draw t} {M : Body.Assignment f p}
variable {A : Occupation B} {h : R ≥ A.first} {ε δ C : ℝ} {a : Load A i h d s₀ ε δ}
variable {G : Housing M d R s₀ C δ}

def activeReading (Y : Engine E) (G : Housing M d R s₀ C δ) (S : Spectrum Y.H) :=
  let level := fun s => closure (Submodule.span ℂ
    {v | ∃ u w, soft x R d.ζ w ∧ v = x.J (G.V s u w)} : Set x.H.E)
  S.P (Set.range (fun j : Fin (s₀+1) => massLevel d R j.val)) = 1 ∧
  ∀ s ∈ Finset.Icc 1 s₀, ∃ A : Op x.H, Body.project A ∧ Set.range A = level s ∧
    S.P {massLevel d R s} =
      Y.parts.left.pull (pullOp E.placed.symm (E.kit.split.left.pull A))

structure Plan (M : Body.Assignment f p) (A : Occupation B) (i : Bool)
    (h : R ≥ A.first) (d : Mesh) (ε C δ : ℝ) where
  start : ℕ
  load : Load A i h d start ε δ
  cell : cellTest load M C
  level : Housing M d R start C δ
  timing : Schedule F d R start
  ends : timing.duration ≤ C*d.θ^3+ε
  route : Route timing
  tape : Tape
  radiation : Receiver timing route tape
  base : Base x d R
  costs : base.frame.p ∈ Set.Icc (1+Real.log (1+Real.log R)) (R^ε) ∧ base.frame.D ≤ R^C

variable (Q : Plan M A i h d ε C δ)
abbrev Plan.Settings := Draw Q.timing
def Plan.incoming (_Q : Plan M A i h d ε C δ) := (A.cols i R h).enter

structure Run (Q : Plan M A i h d ε C δ) (z : Q.Settings) where
  engine : Engine Q.base
  commands : Instructions Q.load z engine Q.level Q.route
  line : Lines engine Q.radiation
  pulses : Relay commands line
  active : Spectrum engine.H
  measuring : activeReading engine Q.level active
  read : Readout Q.tape
  sameBit : read.qubit = (A.cols i R h).lift
  sameEnd : read.last = engine.stop/R^3
  field : ∀ X, read.record.pull X = line.reached Q.incoming engine.stop X
  armedBlank : ∀ X, read.blank.read X = ev (engine.atTime engine.stop x.o) (line.deliver engine.stop X)
  inverse : GuideComparison Q.load Q.radiation z

variable {Q} {r : Q.Settings} (V : Run Q r)
def Run.state (u : Letters.E) (t : ℝ) := V.engine.atTime t (Q.incoming u)
def Run.charge (ε : ℝ) :=
  let U := V.engine
  clockTests U Q.incoming ε C ∧ U.dial.T ≤ R^C ∧
    log2 (Fintype.card Q.tape.String) ≤ R^(2+ε) ∧
    (∀ j ∈ Q.radiation.old, Q.tape.digits j ≤ 2+⌈R^(2+ε)⌉₊) ∧
    (∀ u, |Q.route.recv u - Q.timing.date u| ≤ ε*R^3) ∧
    ∃ avg, offsetAverage V.inverse U.dial avg ∧
      ErrorLE V.read.record.pull avg (R^(-17/8+ε)) ∧
      ErrorLE V.read.record.pull (V.inverse.read 0) (R^(-15/8+ε)) ∧
      ∀ y ∈ Set.Icc 0 V.read.last,
        let q := ageAt (L := Q.route) y + 2*width R
        let part := V.read.d.past y
        q ≤ U.stop ∧ ErrorLE (V.read.record.pull ∘ part)
          (V.line.reached Q.incoming q ∘ part) (R^(-17/8+ε))

def Run.readings (ε : ℝ) :=
  ∀ u, ‖u‖ = 1 →
    let v := Q.incoming u
    let f := fun q => Page.z B.pair F i (q/R^3)
    (∀ q ∈ Set.Icc (startTime B R) (loadTime R),
      rms B.prices.hard (ordinary x (elapsed x q v))
        (R*f q + S_hold B.wave (labels B i R) q) (ε*R)) ∧
    (∀ q ∈ Set.Icc (loadTime R+2) V.engine.stop,
      rms V.active (V.state u q) (R*f q) (ε*R) ∧ V.line.priceAt q v (R*(1-f q)) (ε*R)) ∧
    (∀ q ∈ Set.Icc (loadTime R+R^(-7/8:ℝ)+2*width R) (loadTime R+2+2*width R),
      ∃ P, Body.pressureEffect B i true R ε P ∧
        (ev (V.state u q) (V.engine.field P)).re ≤ R^(-17/4+ε)) ∧
    1-R^(-17/4+ε) ≤ (ev (V.state u V.engine.stop)
      (V.engine.field (QG.ScalarModel.outer x.o x.o))).re

def Run.success (ε ξ γ : ℝ) :=
  V.charge ε ∧ V.readings ε ∧ pageTests B.pair F i V.read R ε ξ (15/8) γ (R^(-15/8+ε))

theorem reachedPrefix (y : ℝ) (X : Op (V.read.d.H (Q.tape.through y))) :
    (V.read.record.pull ∘ V.read.d.past y) X =
      V.line.reached Q.incoming V.engine.stop (V.read.d.past y X) := V.field _
end Driven

end BH
end QG.ScalarModel
