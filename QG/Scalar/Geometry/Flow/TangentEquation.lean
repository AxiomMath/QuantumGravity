import QG.Scalar.Geometry.Flow.ScaleLinearization
import QG.Scalar.Geometry.Dirichlet.HamiltonianBranch
import QG.Scalar.Geometry.Dirichlet.VariationEstimate

/-! Smooth solutions of the homogeneous linearized Hamiltonian equation. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The homogeneous tangent is solved in every weighted Fourier coordinate
on the prescribed closed time slab. -/
def Tangent (y v : ℝ → Amp) (T : ℝ) : Prop :=
  ∀ t, |t| ≤ T → SmoothEnergy (v t) ∧
    ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (G.linearization (y t) (v t)))) t

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
