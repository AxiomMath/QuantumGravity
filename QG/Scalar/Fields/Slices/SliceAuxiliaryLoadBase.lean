import QG.Scalar.Fields.Slices.PhysicalSliceDual

noncomputable section
namespace QG.Scalar.Fields
open QG.Scalar.Geometry.Dirichlet

/-- The observation load after the elliptic operator has been moved onto
its smooth compact spatial coefficients. -/
def SliceEllipticLoad (L : FieldInput →L[ℝ] ℝ) : Prop :=
  ∃ S : Auxiliary 2 →L[ℝ] ℝ, ∀ b : TestAux,
    S (includeAux 2 b) = L (0, includeAux 2 (ellipticAux b))

end QG.Scalar.Fields
