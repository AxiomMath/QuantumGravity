import QG.ScalarModel.BlackHoles.Placement

/-! Volume V · Unoperated orbit from activation, signed unwinding at both dates, free
outgoing wave and all fixed graphs. -/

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
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

variable (A : Occupation B) (i : Bool) (h : R ≥ A.first)
def actualAt (t : ℝ) := (A.cols i R h).atTime t
def late (j : ℕ) (t : ℝ) (v : Letters.E) :=
  D.Q j (lateInput f (actualAt A i h t v))
def component (j : ℕ) (t : ℝ) (v : Letters.E) :=
  let y := late D A i h j t v
  f.occupied.symm (D.cosine j y) + D.second j (D.sine j y)

def graphSmall (x : Realized c) (v : x.H.E) (δ : ℝ) :=
  ∃ y, Graph x.D.energy.operator v y ∧ ‖v‖+‖y‖/c.mass ≤ δ

def orbit (t δ : ℝ) (m : ℕ) :=
  ∀ v, ‖v‖ ≤ 1 →
    let u := actualAt A i h t v
    ∃ y, HasSum (fun j => component D A i h j t v) y ∧ graphSmall x (u-x.J y) δ ∧
    (t ≤ Driven.loadTime R → graphSmall x (u-f.stopped (ordinary x u)) δ) ∧
    ∀ j, active R j →
      let f := fun t => D.sine j (late D A i h j t v)
      ‖D.root j (iteratedDeriv m f t)‖ ≤ δ ∧ (t ≤ Driven.loadTime R → ‖f t‖ ≤ δ)

def ordinaryBound (x : Realized c) (v : x.H.E) (m : ℕ) (δ : ℝ) :=
  (∑' n, ∫⁻ k : Shell n, ∑ j,
    ENNReal.ofReal (((1+n:ℝ)+Body.energy c k)^(2*m)*‖x.F.wave n v k j‖^2)) ≤
      ENNReal.ofReal (δ^2)

def outgoing (U : Iso Letters x.H) (t δ C : ℝ) (j m : ℕ) :=
  ∀ v, ‖v‖ ≤ 1 →
    let u := fun b => actualAt A i h b v
    let d := c.mass*C*R
    x.F.energy.P (Set.Icc 0 d) (U v) = U v ∧
    ordinaryBound x (iteratedDeriv m
      (fun b => ordinary x (u b)-x.F.free (c.length*b) (U v)) t) j δ ∧
    ∃ y z, Graph x.D.energy.operator (u t) y ∧ Graph x.F.energy.operator (ordinary x (u t)) z ∧
      ‖ordinary x y-z‖ ≤ c.mass*δ

/-- The positive half of the *original* block, which alone carries
the two mass records. Q in Placement also includes the extra copies. -/
def clockSector (B : BH.System w f J F) (j : ℕ) (v : x.H.E) :=
  let d := B.clock
  let E := (d.join j).left.pull (bandProject d.data j)
  let L := (d.join j).right.pull (d.line.X.P (Set.Ioi (3*Δ d.s j)))
  d.put j (L (E (blockVector d j v)))

def activeClock (B : BH.System w f J F) (R : ℝ) (v : x.H.E) :=
  ∑' j, if active R j then clockSector B j v else 0

theorem outsideOriginal (B : BH.System w f J F) (j : ℕ) (v : x.H.E)
    (h : (B.clock.join j).left.pull (bandProject B.clock.data j) (blockVector B.clock j v) = 0) :
    clockSector B j v = 0 := by
  simp only [clockSector, h, map_zero]

/-- Inputs to both analyses are in ordinary coordinates. P selects the
original summand after the positive inverse, before the vacancy and the
nonempty residual test. The second comparison omits P. -/
structure Inverse (B : BH.System w f J F) (a : Inputs B)
    (i l : Bool) (R ε : ℝ) where
  aux : Hilbert
  H : Hilbert
  split : Split x.H aux H
  U : Iso x.H H
  prior : Iso x.H H
  comparison : ∀ v, prior v = U (ordinary x (f.stopped v))
  P : Op H
  vac : Op x.H
  annulus : Body.project vac ∧ ∀ v, vac v = v ↔ annulusEmpty x a.e v
  original : Body.project P ∧
    ∀ v, ‖P (U v)‖ = ‖activeClock B R (x.J v)‖
  Q : Op H
  flags : Q = split.left.pull (vac-QG.ScalarModel.outer x.o x.o)
  G : Spectral H Tag
  event : Set Tag
  successful : MeasurableSet event ∧ ∀ u, u ∈ event ↔ selected u ∧ active R u.1 ∧
    |shift u-origin B.Y i R| + |total u-B.Y.center i R| + ‖centre u‖ +
    R*|prompt u-Zstar B.Y i R| + |M u-Mstar B.Y i R| ≤ R^ε
  measurement : ∀ v,
    ‖G.P event (Q (P (U v)))‖^2 = Body.success B (.bare i l) R ε (x.J v)
  auxiliary : ∀ v, G.P event (Q (U v)) = G.P event (Q (prior v))

def pressure (B : BH.System w f J F) (a : Inputs B) :=
  ∀ i l, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ R in atTop, Nonempty (Inverse B a i l R ε) ∧
    ∃ P, Body.pressureEffect B i l R ε P ∧
      1-ε ≤ (ev (actual B.pair w i R (Body.mark l*R^3)) P).re

end IdleLaw

end BH
end QG.ScalarModel
