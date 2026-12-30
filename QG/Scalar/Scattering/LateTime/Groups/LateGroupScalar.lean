import QG.Scalar.Scattering.LateTime.Groups.LateCartesianPull
import QG.Scalar.Scattering.LateTime.Angles.LateRestBoost
import QG.Scalar.Scattering.Delay.FieldRestForward

/-! The scalar log-mass operator on a single raw Cartesian spin.
The change of screen is performed on each side of this operator. -/

noncomputable section
open MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

def lateGroupScalar (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) :
    LowerClockCartesianL2 m n →L[ℂ] LowerClockCartesianL2 m n :=
  let U := (lateCartesianPull c ϑ m n).toContinuousLinearMap
  U.adjoint.comp ((fieldRestWidth ϑ (some w) m n).comp U)

/-- In each orientation i labels the source and j labels the target. -/
def lateGroupTransport (c : Constants) (out : Bool) {m : ℕ} (i j : Spins (2+m))
    (p : Shell (2+m)) : ℂ :=
  let q := c.hbar • p
  if out then fixedTotalSpinCoeff (total q) (restShape q) i j
  else lateRestSpin (total q) q i j

end QG.Scalar.Scattering
