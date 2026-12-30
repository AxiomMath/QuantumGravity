import QG.Scalar.Geometry.Dirichlet.SpatialWord

/-! The quadratic form of the instantaneous reduced Hessian summed over
ordered spatial derivatives. Including the empty word gives the low
frequency term of the symmetrized energy. -/

noncomputable section
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical.BH.RegularFlow

variable {c : Constants} {n : ℕ}

def PhaseGradient.wordRemainder {B : StationaryEnergy c} (G : PhaseGradient B)
    (a : Fin n → Axis) (y : Amp) : Amp :=
  spatialWord a (G.grad y) - G.linearization y (spatialWord a y)

def StationaryEnergy.wordEnergy (B : StationaryEnergy c) (a : Fin n → Axis) (y : Amp) : ℝ :=
  fderiv ℝ (fderiv ℝ B.e) (coordinates 2 y)
    (coordinates 2 (spatialWord a y)) (coordinates 2 (spatialWord a y))

def StationaryEnergy.sobolevEnergy (B : StationaryEnergy c) (m : ℕ) (y : Amp) : ℝ :=
  ∑ n ∈ Finset.range (m+1), ∑ a : Fin n → Axis, B.wordEnergy a y

end QG.Scalar.Geometry.Dirichlet
