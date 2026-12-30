import QG.Scalar.Scattering.Trees.Expansion.FastTreeOperator

/-! The common momentum chart for the two connected pair contractions.
A crossing transfers p between legs. In the other channel the parent
momentum is the output total. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

def softMarkInput (cross : Bool) (q : Shell 2) (p : Space3) : Shell 2 :=
  if cross then ![p + q 1,q 0 - p] else ![p,q 0 + q 1 - p]

def softMarkPair (cross last : Bool) (q : Shell 2) (p : Space3) : Space3 × Space3 :=
  if cross then (p,if last then q 0 - p else q 1)
  else if last then (q 0,q 1) else (p,q 0 + q 1 - p)

structure SoftMarkArrow where
  vertex : FastTreeVertex
  x : Component
  y : Component
  d : Component
  adjoint : Bool
  reverse : Bool

def SoftMarkArrow.value (X : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (j : ℕ) (a : ℝ) (z : Space3 × Space3) : ℂ :=
  let b := X.vertex.value c (lateShear c).cut D j a X.x X.y X.d
    (if X.reverse then z.swap else z)
  if X.adjoint then conj b else b

def softMarkProduct (cross : Bool) (X Y : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (j : ℕ) (a : ℝ) (q : Shell 2) (p : Space3) : ℂ :=
  X.value c D j a (softMarkPair cross false q p) *
    Y.value c D j a (softMarkPair cross true q p)

end QG.Scalar.Scattering
