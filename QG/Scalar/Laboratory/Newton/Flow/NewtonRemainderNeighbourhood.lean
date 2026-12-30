import QG.Scalar.Laboratory.Newton.Flow.NewtonInverseDilation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilationPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonStationaryNeighbourhood
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

/-! The physical remainder scales on an open strong neighbourhood. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private inverseShear inverseShear_hasFDerivAt physicalRemainder_eq
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- Pull back the stationary scaling neighbourhood by the inverse shear and
subtract the freely scaling quadratic energy. -/
theorem newton_remainder_neighbourhood {c : Constants} {a s : ℝ}
    (ha : 0 < a) (hs : 1 ≤ s) (hr : 3 * Real.sqrt (c.mass * a) < (einsteinStationary c).radius)
    {x : ↥freeSpace}
    (hx : Real.sqrt (Fintype.card Component) * ‖inverseShear c x‖ < Real.sqrt (c.mass * a) / 4)
    (hu : s * weakNorm (inverseShear c x) ^ 2 < 2 * (c.mass * a)) :
    ∀ᶠ z in 𝓝 x, trialEinsteinPhysicalRemainder c (newtonPhaseDilation (zero_lt_one.trans_le hs) z) =
      s * trialEinsteinPhysicalRemainder c z := by
  have hStationary := newton_stationary_neighbourhood (einsteinStationary c) ha hs hr hx hu
  have hCont := (inverseShear_hasFDerivAt c x).continuousAt
  filter_upwards [hCont.tendsto.eventually hStationary] with z hz
  change (einsteinStationary c).e (newtonPhaseDilation (zero_lt_one.trans_le hs) (inverseShear c z) : Phase) =
    s * (einsteinStationary c).e (inverseShear c z : Phase) at hz
  simp only [physicalRemainder_eq, newton_inverse_shear_dilation, strongFree_weakNorm,
    newtonPhaseDilation_weakNorm, mul_pow, Real.sq_sqrt (zero_le_one.trans hs), hz, mul_sub]

end QG.Scalar.Laboratory
