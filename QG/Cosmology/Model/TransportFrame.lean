import QG.Cosmology.Model.PlanarEnd

/-! Volume VI · Transported real axes, two long-flight momenta and classical generator. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

def UV (v : Amp) : Amp × Amp :=
  (fun k b => (v k b + realMate v k b) / Real.sqrt (2 * ‖k‖),
   fun k b => -Complex.I * Real.sqrt (‖k‖ / 2) * (v k b - realMate v k b))

def scalarMode (t r : ℝ) : ℂ :=
  (x t + Complex.I / r) / Real.sqrt (2*r) * cis (-r * date t)
def scalarMomentum (t r : ℝ) : ℂ :=
  -Complex.I * a t * Real.sqrt (r/2) * cis (-r * date t)

def Step (lo hi : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j f) ∧ (∀ r, f r ∈ Set.Icc 0 1) ∧
  (∀ r, r ≤ lo → f r = 0) ∧ ∀ r, hi ≤ r → f r = 1

structure FilterChoice where
  χ : ℝ → ℝ
  low : ℝ → ℝ
  ζ : ℝ → ℝ
  early : ℝ
  smooth : Step (1/2) 1 (1 - χ) ∧ Step 1 2 (1 - low) ∧
    1 < early ∧ Step early (2*early) ζ
  pass : ℝ → Row → Row
  kernel : Test
  symbol : ∀ k, transform kernel k = ((2*Real.pi) ^ (-1.5 : ℝ) * low ‖k‖ : ℝ)
  cutoff : ∀ l > 0, ∀ q b y, pass l q b y =
    ∫ z, l ^ 3 * kernel (l • (y-z)) * q b z

/-- Remove R on the right, insert the low TT shear at zero, then propagate. -/
def framed (h : FilterChoice) (u : ℝ) (v : Amp) : Amp × Amp :=
  let z := freeFlight (-u) v
  let z' : Amp := fun k b => z k b +
    if b = sc then 0 else h.χ ‖k‖ * (UV z).2 k b / (‖k‖ * Real.sqrt (2*‖k‖))
  let w := UV (freeFlight u z')
  (fun k b => (1-u) * w.1 k b - w.2 k b / (‖k‖ ^ 2 : ℝ), w.2)

/-- Inverse transform in the weak sense. The second output is P/a before the shear. -/
def dualPair (f : Amp) (q : Row) (neutral : Bool) : Prop :=
  ∀ b (h : Test), (neutral = true → b = sc → (∫ y, h y) = 0) →
    Integrable (fun k => conj (transform h k) * f k b) ∧
    ((∫ y, h y * q b y : ℝ) : ℂ) = ∫ k, conj (transform h k) * f k b

def derivativeRow (F : Row → ℝ) (q v : Row) :=
  reduced v ∧ ∀ h, test h → HasDerivAt (fun t : ℝ => F (q + t • h)) (pair h v) 0

structure Chart where
  f : FilterChoice
  solve : Row → Row → Aux
  dq : Row → Row → Row
  dw : Row → Row → Row
  shear : ℝ → Row → Row
  axes : ℝ → Amp → Data

variable (e : Chart)

def E (q w : Row) := energy q w (e.solve q w)
def V (q : Row) := E e q 0 - gradSq q / 2
def primitive (b : ℝ) (q : Row) :=
  ∫ l in (1 : ℝ)..b, e.f.ζ l * V e (e.f.pass l q)

def variations (q w : Row) : Prop :=
  Regular q w (e.solve q w) ∧ derivativeRow (fun r => E e r w) q (e.dq q w) ∧
  derivativeRow (E e q) w (e.dw q w) ∧
  ∀ h k, test h → test k →
    let p := fun r : ℝ => e.solve (q + r • h) (w + r • k)
    (∀ᶠ r in 𝓝 (0 : ℝ), Regular (q + r • h) (w + r • k) (p r)) ∧
    EndBounds (fun y => Matrix.of fun i j =>
      deriv (fun r => spatial (q + r • h) (p r) y i j) 0)
      (fun y => Matrix.of fun i j => deriv (fun r => momentum (p r) y i j) 0)
      (fun y => deriv (fun r => (p r).lapse y) 0)
      (fun i y => deriv (fun r => (p r).V i y) 0) (h sc) (k sc)

def Q (u : ℝ) (v : Amp) := (e.axes u v).1
def Sigma (u : ℝ) (v : Amp) := (e.axes u v).2
def Pscaled (u : ℝ) (v : Amp) := Sigma e u v - e.shear (1-u)⁻¹ (Q e u v)
def W (u : ℝ) (v : Amp) := (1-u) • Pscaled e u v
def B (u : ℝ) (v : Amp) := (1-u)⁻¹ • (Pscaled e u v + e.dq (Q e u v) 0)
def solved (u : ℝ) (v : Amp) := e.solve (Q e u v) (W e u v)

def frameEnergy (v : Amp) : ℝ := ∫ k, ‖k‖ * sq v k
def interaction (u : ℝ) (v : Amp) :=
  let b := (1-u)⁻¹
  let q := Q e u v
  b ^ 2 * (E e q (W e u v) - quadratic q ((1-u) • Sigma e u v) -
    e.f.ζ b * V e (e.f.pass b q))

def admissible (u : ℝ) (v : Amp) :=
  let q := Q e u v
  let b := (1-u)⁻¹
  Amplitude v ∧ dualPair (framed e.f u v).1 q false ∧
  dualPair (framed e.f u v).2 (Sigma e u v) false ∧
  variations e q (W e u v) ∧ variations e q 0 ∧
  derivativeRow (primitive e b) q (b • e.shear b q) ∧
  ∀ l ∈ Set.uIcc 1 b, Regular (e.f.pass l q) 0 (e.solve (e.f.pass l q) 0)

def solution (v : ℝ → Amp) : Prop :=
  ∀ u ∈ future, u < 1 → admissible e u (v u) ∧
    let q := Q e u (v u)
    let w := W e u (v u)
    ∀ i y,
      HasDerivAt (fun t => Q e t (v t) i y) (e.dw q w i y) u ∧
      HasDerivAt (fun t => W e t (v t) i y)
        (-e.dq q w i y - 2 * w i y / (1-u)) u

end DS

end QG.ScalarModel
