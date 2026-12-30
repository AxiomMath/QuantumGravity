import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkGeneric
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkRate
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkAssemble
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkIncident
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkRoutes
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkCutoff
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLocation

/-! A fixed spin and ordering in the opposite-end contraction.
The transferred leg is p and the other daughters are q₀-p and q₁.
The active pair is selected independently of the incoming split. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift Fields

def softMarkSplitValue (c : Constants) (D : RareGapCut) (X : SoftMarkArrow)
    (π : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 2)) (m : Spins 2) (j : ℕ)
    (a t : ℝ) (u : Sector 2) (v : Shell 3) : ℂ :=
  let y := v ∘ π
  cis (t * softMarkSplitGap y) * (X.value c D j 1 (y 0,y 1) *
    cartesian c (rescalePacket a u) (fastTreeIncident y ∘ σ) m)

def softMarkInsert (a : ℝ) (k : Shell 1) (w : Shell 3) : Shell 4 :=
  Fin.insertNth (2 : Fin 4) (a^6 • k 0) (a • w)

structure SoftMarkExchange where
  split : SoftMarkArrow
  join : SoftMarkArrow
  slots : Equiv.Perm (Fin 3)
  order : Equiv.Perm (Fin 3)
  pair : Equiv.Perm (Fin 2)
  turn : Bool
  input : Spins 2
  emitter : Fin 2
  output : Spins 4
  spin : Spins 2

namespace SoftMarkExchange
variable (A : SoftMarkExchange)

/-- The three hard momenta in the order just after raising. -/
def post (q : Shell 2) (p : Space3) : Shell 3 := fastTreeDaughters q p ∘ A.slots

def row (c : Constants) (a : ℝ) (x : Shell 1 × Shell 2) (p : Space3) : Shell 3 :=
  softShiftShell a (c.hbar • firstTwo (A.post x.2 p)) (c.hbar • x.1 0)

/-- The incoming daughters and bystander, in hard units, before the raising. -/
def source (c : Constants) (a : ℝ) (x : Shell 1 × Shell 2) (p : Space3) (z : Sample) : Shell 3 :=
  softMarkReturn c a (A.row c a x p) (A.post x.2 p 2) A.emitter z ∘ A.order

def phase (c : Constants) (a t s d : ℝ) (x : Shell 1 × Shell 2) (p : Space3) (z : Sample) : ℝ :=
  softMarkSampleGap c a (a*t) (a*d) (A.row c a x p) (A.post x.2 p 2) A.emitter A.order z +
    a*s * (‖x.2 0‖ - (‖p‖ + ‖x.2 0 - p‖))

def amplitude (c : Constants) (D : RareGapCut) (B : ℝ) (j : ℕ) (a : ℝ) (u : Sector 2)
    (χ : Shell 1 × Shell 2 → ℝ) (x : Shell 1 × Shell 2) (p : Space3) (z : Sample) : ℂ :=
  let v := A.source c a x p z
  (χ x : ℂ) * A.split.scaled c D j a (v 0,v 1) *
    A.join.scaled c D j a (softMarkTurn A.turn x.2 p) *
    softMarkRate c B a (A.row c a x p) A.emitter A.output A.spin z *
    cartesian c u (fastTreeIncident v ∘ A.pair) A.input

def sample (c : Constants) (D : RareGapCut) (B : ℝ) (j : ℕ) (a t s d : ℝ) (u : Sector 2)
    (χ : Shell 1 × Shell 2 → ℝ) (x : Shell 1 × Shell 2) (p : Space3) (z : Sample) : ℂ :=
  cis (A.phase c a t s d x p z) * A.amplitude c D B j a u χ x p z

end SoftMarkExchange

end QG.Scalar.Scattering
