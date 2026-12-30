import QG.Scalar.Scattering.LateTime.Angles.LateAngularLoop
import QG.Scalar.Scattering.LateTime.Angles.LateAngularEdge

/-! The two angular coefficients on the low-energy plateau. The last
argument is fixed by the mass and the spin patterns before resampling. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

def lateAngularFactors (A : CollisionData) (ξ r h : ℝ) : ℝ × ℝ :=
  let d := r*(1-r)
  let w := ξ * Real.sqrt (1-d)
  let v := d / (1-d) ^ (3/2 : ℝ)
  let z := 4*w/v
  let y := hStar*w
  let Q := edgeQ A.χ w v
  (Real.pi*z*Q + Q^2*(loopInput ξ r A.μ A.contact).re,
    Q*(A.u y/y) + h*A.bump (1-2*r))

end QG.Scalar.Scattering
