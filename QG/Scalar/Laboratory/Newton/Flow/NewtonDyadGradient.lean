import QG.Scalar.Laboratory.Newton.Flow.NewtonMassCut
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradient

/-! Gradient of a single limiting dyadic contribution on the reference. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Geometry.Dirichlet

set_option autoImplicit false

/-- Here e is the free energy at x, R is the interaction energy, and
g its physical gradient. The second term differentiates the partition.
The factor s is L divided by the selected dyadic radius. -/
def newtonDyadGradient (c : Constants) (a s e R : ℝ) (x g : ↥freeSpace) : ↥freeSpace :=
  let u := s*e
  let p := newtonMassCut c a
  (c.mass⁻¹ ^ 2) • ((u^2 * p u) • g +
    (s * (2*u * p u + u^2 * deriv p u) * R) • x)

end QG.Scalar.Laboratory
