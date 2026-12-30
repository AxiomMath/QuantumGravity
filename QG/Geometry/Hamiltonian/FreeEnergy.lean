import QG.Geometry.Hamiltonian.SolutionBall

/-! Euclidean energy and the squared gradient norms in the weak estimate. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

def tensorSquare (p : TT) (x : Space3) := ∑ i, ∑ j, (p.val i j x)^2

def tensorGradient (q : TT) (x : Space3) := ∑ i, ∑ j, gradientSquare (q.val i j) x

def freeDensity (z : Label) (x : Space3) :=
  (tensorGradient z.1.1 x + gradientSquare z.1.2 x + tensorSquare z.2.1 x + (z.2.2 x)^2) / 2

def freeEnergy (z : Label) : ℝ := ∫ x, freeDensity z x

def potentialSquare (p : Potentials) (x : Space3) :=
  gradientSquare p.u x + longitudinalSquare p.Y x

def totalSquare (z : Label) (p : Potentials) (x : Space3) :=
  freeDensity z x + potentialSquare p x

structure PotentialEnd (p : Potentials) : Prop where
  scalar : EndField p.u
  vector (i : Axis) : EndField (p.Y i)

end QG.Geometry
