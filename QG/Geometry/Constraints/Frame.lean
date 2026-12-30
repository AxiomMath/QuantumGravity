import QG.Geometry.Constraints.MatrixCalc
import QG.Geometry.Constraints.SpinAlgebra

/-! Frame conventions for the divergence identity. F maps coordinate
vectors to frame components and e maps back. Greek connection indices
in the source are represented by the two matrix indices of omega. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

def christ (h : Metric3) (i : Axis) (x : Space3) : Mat3 :=
  Matrix.of fun j k => gamma3 h x j i k

def omega (h F e : Metric3) (i : Axis) (x : Space3) : Mat3 :=
  (F x * christ h i x - matD F i x) * e x

def curvature (A : Axis → Metric3) (i j : Axis) (x : Space3) : Mat3 :=
  matD (A j) i x - matD (A i) j x + (A i x * A j x - A j x * A i x)

structure OrthoFrame (h F e : Metric3) : Prop where
  metric : MatSmooth 2 h
  coframe : MatSmooth 2 F
  frame : MatSmooth 2 e
  christoffel (i : Axis) : MatSmooth 1 (christ h i)
  det (x : Space3) : 0 < (h x).det
  square (x : Space3) : (F x)ᵀ * F x = h x
  left (x : Space3) : F x * e x = 1
  right (x : Space3) : e x * F x = 1

abbrev SpinField := Space3 → Spinor

def spinD (ψ : SpinField) (i : Axis) (x : Space3) : Spinor :=
  fun r => partialD (fun y => ψ y r) i x

def covSpin (Ω : Axis → Metric3) (ψ : SpinField) (i : Axis) (x : Space3) : Spinor :=
  spinD ψ i x + (spinLift (Ω i x)) *ᵥ ψ x

def frameSpin (e : Metric3) (Ω : Axis → Metric3) (ψ : SpinField) (x : Space3) (a : Axis) :
    Spinor := ∑ i, e x i a • covSpin Ω ψ i x

def spinBivector (a b : Axis) : EndSpin := kr a b • (1 : EndSpin) - pauli a * pauli b

def gravCurrent (v : Function3) (e : Metric3) (Ω : Axis → Metric3) (ψ : SpinField)
    (i : Axis) (x : Space3) : ℝ :=
  ∑ j, ∑ a, ∑ b, v x * e x i a * e x j b *
    spinPair (ψ x) (spinBivector a b) (covSpin Ω ψ j x)

def momCurrent (P F : Metric3) (ψ : SpinField) (i : Axis) (x : Space3) : ℝ :=
  ∑ j, ∑ a, P x i j * F x a j * spinPair (ψ x) (pauli a) (ψ x)

def frameStress (c : Constants) (h P F : Metric3) (x : Space3) : Mat3 :=
  (c.gamma / Real.sqrt (h x).det) • (F x * P x * (F x)ᵀ)

end QG.Geometry
