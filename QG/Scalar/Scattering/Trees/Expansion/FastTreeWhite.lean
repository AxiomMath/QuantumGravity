import QG.Scalar.Scattering.Trees.Expansion.FastTreeParity
import QG.Scalar.Scattering.DatedPackets.FastShearAnnular

/-! The creation coefficient of the ordered shear on three projected
Cartesian components, before applying its radial cutoff. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

def fastTreeTurn (i : Component) : ℂ := if i = sc then Complex.I else 1

def fastTreeWhite (c : Constants) (s : Spins 3) (z : Space3 × Space3) : ℂ :=
  ((conj (fastShear_uncut c (planeTriple z) s) + fastShear_uncut c (-(planeTriple z)) s) / 2) *
    conj (fastTreeTurn (s 0)) * conj (fastTreeTurn (s 1)) * fastTreeTurn (s 2)

def fastTreeShear (c : Constants) (x y d : Component) (z : Space3 × Space3) : ℂ :=
  (6 / ((c.hbar : ℂ) * Real.sqrt 2)) * ∑ s : Spins 3, fastTreeWhite c s z *
    screenCoordinate x z.1 (s 0) * screenCoordinate y z.2 (s 1) *
    screenCoordinate d (z.1 + z.2) (s 2)

end QG.Scalar.Scattering
