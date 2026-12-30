import QG.ScalarModel.BlackHoles.Rotor

/-! Volume V · Band-limited autonomous clock. Actual coupled Hamiltonian on the domain of
the bare sum. -/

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

variable {d : Mesh}
def width (R : ℝ) := R^(-15/16:ℝ)
def central (R : ℝ) := R^(31/32:ℝ)
def dimension (R T : ℝ) := ⌊T*central R/Real.pi⌋₊+1
def modePrice (T : ℝ) (j : ℕ) := 2*Real.pi*j/T

structure Dial (R : ℝ) where
  T : ℝ
  pos : 0 < T
  bump : ℝ → ℝ
  shape : unitBump bump
  state : (Dits (dimension R T)).E
  initial : ‖state‖ = 1 ∧ ∃ c > (0:ℝ), ∀ j : Fin (dimension R T),
    ⟪ket j,state⟫_ℂ =
      c * (∫ q in -T/2..T/2, bump (q/width R) * cis ((central R-modePrice T j.val)*q)) /
        Real.sqrt (width R*T)

abbrev Dial.H {R : ℝ} (d : Dial R) := Dits (dimension R d.T)
def tick (d : Dial R) : Op d.H :=
  ∑ j : Fin (dimension R d.T), modePrice d.T j.val • diag j

def cutoff {K : Hilbert} (U : ℝ → Op K) (T : ℝ) (m n : ℕ) (v : K.E) :=
  T⁻¹ • ∫ q in (0:ℝ)..T, cis ((modePrice T n-modePrice T m)*q) • U q v

structure Engine (B : Base x d R) where
  dial : Dial R
  H : Hilbert
  parts : Split B.kit.H dial.H H
  stop : ℝ
  after : loadTime R+3 < stop ∧ 2*stop < dial.T
  schedule : ℝ → Op B.kit.H
  positive : (∀ q, 0 ≤ schedule q) ∧ Continuous schedule ∧
    tsupport schedule ⊆ Set.Icc (loadTime R) stop
  control : Op H
  compressed : ∀ i j : Fin (dimension R dial.T), ∀ u v,
    ⟪parts.pair u (ket i),control (parts.pair v (ket j))⟫_ℂ =
      ⟪u,cutoff schedule dial.T i.val j.val v⟫_ℂ
  base : Spectrum H
  sum : ∀ t v a, base.bounded (forward 1 t) (parts.pair v a) =
    parts.pair (B.kit.free (c.length*t) v) a
  total : Spectrum H
  aut : ∀ v y, Graph total.operator v y ↔ Graph base.operator v
    (y - parts.right.pull (tick dial) v - control v)
  evolution : ℝ → Unitary H H
  wait : ∀ t v, evolution t v = total.bounded (forward 1 t) v
  start : Iso x.H H
  independent : ∀ v, start v = parts.pair (B.install v) dial.state

variable {E : Base x d R} (Y : Engine E)
def Engine.field := Y.parts.left.pull ∘ E.kit.split.left.pull
def Engine.stock := Y.parts.left.pull ∘ E.kit.split.right.pull ∘ E.extras.left.pull
def Engine.atTime (t : ℝ) := (Y.evolution t).toLinearIsometry.comp Y.start
def Engine.energyRead (u : x.H.E) (t : ℝ) :=
  (ev (Y.atTime t u) (Y.parts.right.pull (tick Y.dial))).re

def clockTests (U : Iso Letters x.H) (ε C : ℝ) :=
  let P := tick Y.dial
  let d := Y.dial
  let m := (ev d.state P).re
  Y.total.nonnegative ∧ Real.log (dimension R d.T) ≤ C*Real.log R ∧
    |m-central R| ≤ ε ∧ ‖P d.state - m • d.state‖ ≤ C/width R ∧
    ∀ v, ‖v‖ = 1 →
      let a := U v
      let p := Y.energyRead a
      let ψ := fun t => Y.atTime t a
      (∀ t ∈ Set.Icc 0 Y.stop, Y.total.law (ψ t) = Y.total.law (ψ 0)) ∧
      rms Y.total (ψ 0) (rawMean Y.total (ψ 0)) (R^(15/16+ε)) ∧
      |p Y.stop-p 0| ≤ ε ∧ IntervalIntegrable (deriv p) volume 0 Y.stop ∧
      (∫ t in (0:ℝ)..Y.stop, |deriv p t|) ≤ R^(1+ε)

theorem commonOffset (v : x.H.E) :
    Y.start v = Y.parts.pair (E.install v) Y.dial.state := Y.independent v
end Driven

end BH
end QG.ScalarModel
