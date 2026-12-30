import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadHessian

/-! The second derivative of a physical scalar on a real label line
and the Weyl commutator of the quadratic coefficient. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The sign is fixed by the scalar term of the displacement law.
Only the diagonal is needed, since the screen differential and the
linearized strong gradient both give symmetric real pairings. -/
def HighSecond (c : Constants) (x : Amp) (a : Amp → ℝ)
    (Q : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))) : Prop :=
  ∀ v : Amp, Amplitude v → (∀ m, Amplitude (weightAmp (labelWeight m) v)) →
    let b := fun r : ℝ => a (x + r • v)
    (∀ᶠ r in 𝓝 (0:ℝ), DifferentiableAt ℝ b r) ∧
      ∃ g, BroadHessian c v g Q ∧ HasDerivAt (deriv b) (2 * (pairAmp v g).im) 0

end QG.Scalar.Fields
