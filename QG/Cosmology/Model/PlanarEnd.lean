import QG.ScalarModel.Histories
import QG.ScalarModel.Canonical

/-! Volume VI · The planar CMC chart, end conditions and shift quotient. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

open scoped Matrix.Norms.Frobenius

def ell (c : Constants) := Real.sqrt (32 * Real.pi * c.G * c.hbar)
def hubble (c : Constants) (L : ℝ) := 1 / (L * ell c)
def cosmological (c : Constants) (L : ℝ) := 3 * hubble c L ^ 2
def start : ℝ := -1/2
def x (t : ℝ) := Real.exp (-t)
def a (t : ℝ) := Real.exp t
def date (t : ℝ) := 1 - x t
def future := Set.Icc (date start) 1
def K (L : ℝ) := L ^ (0.00001 : ℝ)
def m (L : ℝ) := Real.log (Real.exp 1 + L)
def price (L : ℝ) := L ^ (-2 + 0.0004 : ℝ)

abbrev Row := Component → Function3
abbrev Data := Row × Row

def matrix (q : Row) (y : Space3) : Mat3 := Matrix.of fun i j => q (tt i j) y
def pair (p q : Row) : ℝ := ∫ y, ∑ b, p b y * q b y
def smooth (q : Row) := ∀ b (j : ℕ), ContDiff ℝ j (q b)
def reduced (q : Row) : Prop :=
  (∀ i j, q (tt i j) = q (tt j i)) ∧
  (∀ y, (matrix q y).trace = 0) ∧ ∀ i y, ∑ j, partialD (q (tt i j)) j y = 0

def test (q : Row) : Prop :=
  reduced q ∧ smooth q ∧ ∀ b, HasCompactSupport (q b)

def sob (n : ℕ) (q : Row) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (n+1), ∑ r : Fin j → Axis,
    if Monotone r then ∑ b, ∫ y, (spatialDerivative (q b) (List.ofFn r) y) ^ 2 else 0)

def size (n : ℕ) (d : Data) := Real.sqrt (sob n d.1 ^ 2 + sob n d.2 ^ 2)

/-- Only the total data have to be transverse and neutral. Repeated centres are allowed. -/
def Launch (ε : ℝ) (d : Data) : Prop :=
  smooth d.1 ∧ smooth d.2 ∧ reduced d.1 ∧ reduced d.2 ∧ (∫ y, d.2 sc y) = 0 ∧
  (∃ y : Fin 8 → Space3, ∀ z, (∀ i, 4 < ‖z - y i‖) → ∀ b, d.1 b z = 0 ∧ d.2 b z = 0) ∧
  size 96 d ≤ ε

def gradSq (q : Row) := ∫ y, ∑ b, ∑ i, (partialD (q b) i y) ^ 2
def quadratic (q w : Row) := (gradSq q + pair w w) / 2

def g (q : Row) : Metric3 := fun y => NormedSpace.exp (matrix q y)
def div (v : Vector3) (y : Space3) := ∑ i, partialD (v i) i y

def lie (v : Vector3) (h : Metric3) (y : Space3) : Mat3 := Matrix.of fun i j =>
  ∑ k, (v k y * partialD (fun z => h z i j) k y +
    h y k j * partialD (v k) i y + h y i k * partialD (v k) j y)

def tf (v : Mat3) : Mat3 := v - (v.trace / 3) • (1 : Mat3)

def lap (h : Metric3) (f : Function3) (y : Space3) :=
  ∑ i, ∑ j, (h y)⁻¹ i j * (partialD (partialD f j) i y -
    ∑ k, gamma3 h y k i j * partialD f k y)

def curvature (q : Row) (y : Space3) :=
  scalar3 (g q) y - (∑ i, ∑ j, (g q y)⁻¹ i j *
    partialD (q sc) i y * partialD (q sc) j y) / 4

structure Aux where
  Y : Vector3
  ψ : Function3
  lapse : Function3
  V : Vector3
  C : Metric3
  speed : Metric3

def shiftedB (w : Row) (p : Aux) (y : Space3) :=
  matrix w y + tf (lie p.Y (fun _ => 1) y)
def spatial (q : Row) (p : Aux) : Metric3 := fun y => (p.ψ y ^ 4) • g q y
def kinetic (q w : Row) (p : Aux) (y : Space3) :=
  ((g q y * p.C y * g q y * p.C y).trace + (w sc y) ^ 2) / 4

def inverseExp (q b d : Mat3) : Prop :=
  d.transpose = d ∧ fderiv ℝ (NormedSpace.exp : Mat3 → Mat3) q d = b

def Solve (q w : Row) (p : Aux) : Prop :=
  reduced q ∧ reduced w ∧ ∀ y,
    let B := shiftedB w p y
    let D := kinetic q w p y
    let h := spatial q p
    0 < p.ψ y ∧ p.lapse y ∈ Set.Ioc 0 1 ∧ inverseExp (matrix q y) B (p.C y) ∧
    (∀ j, (∑ i, partialD (fun z => (g q z * p.C z) j i) i y) -
      dot3 B (Matrix.of fun a b => partialD (q (tt a b)) j y) / 2 =
      w sc y * partialD (q sc) j y / 2) ∧
    -8 * lap (g q) p.ψ y + curvature q y * p.ψ y = D / p.ψ y ^ 7 ∧
    -lap h p.lapse y + D / p.ψ y ^ 12 * p.lapse y = 0 ∧
    inverseExp (matrix q y)
      ((p.lapse y / p.ψ y ^ 6) • (g q y * p.C y * g q y) + lie p.V (g q) y -
        (2 / 3 * div p.V y) • g q y) (p.speed y) ∧
    ∀ j, ∑ i, partialD (fun z => p.speed z j i) i y = 0

def decay (d : ℝ) (f : Function3) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n f) ∧ ∀ r : List Axis, ∃ C > (0 : ℝ),
    (∀ y, |spatialDerivative f r y| ≤ C / bracket y ^ (d + r.length)) ∧
    ∀ y z, ‖z - y‖ ≤ bracket y / 2 →
      |spatialDerivative f r y - spatialDerivative f r z| ≤
        C / bracket y ^ (d + r.length) * Real.sqrt (‖z - y‖ / bracket y)

def EndBounds (h P : Metric3) (N : Function3) (V : Vector3) (φ πs : Function3) : Prop :=
  (∀ i j, decay 1 (fun y => h y i j) ∧ decay 1.5 (fun y => tf (h y) i j) ∧
    decay 2 (fun y => P y i j)) ∧ decay 3.5 (fun y => (P y).trace) ∧
  decay 1 N ∧ (∀ i, decay 1 (V i)) ∧ decay 1.5 φ ∧ decay 2.5 πs ∧
  Integrable (fun y => ∑ i, ∑ j, partialD (partialD (fun z => h z i j) i) j y -
    grad2 (fun z => (h z).trace) y)

def deviation (q : Row) (p : Aux) : Metric3 := fun y => spatial q p y - 1
def momentum (p : Aux) : Metric3 := fun y => (p.ψ y ^ 4)⁻¹ • p.C y
def Regular (q w : Row) (p : Aux) :=
  Solve q w p ∧ EndBounds (deviation q p) (momentum p) (p.lapse - 1) p.V (q sc) (w sc) ∧
    (∀ i, Tendsto (p.Y i) (Bornology.cobounded _) (𝓝 0)) ∧
    Integrable (fun y => kinetic q w p y / p.ψ y ^ 7 - curvature q y * p.ψ y)

def energy (q w : Row) (p : Aux) :=
  2 * ∫ y, kinetic q w p y / p.ψ y ^ 7 - curvature q y * p.ψ y

def rate (q : Row) (p : Aux) (y : Space3) := Real.sqrt
  (p.lapse y ^ 2 - ∑ i, ∑ j, spatial q p y i j * p.V i y * p.V j y)

end DS

end QG.ScalarModel
