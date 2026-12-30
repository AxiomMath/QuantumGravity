import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareError
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareFlight
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreeReturn

/-! Sum of the quadratic coefficients after subtracting the same primitive at both ends. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Recognition hiding duration

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The two residuals at the boundary of a partial word are kept before
taking the limit. Each dated contribution is a pulse at the running
linear label, freely transported through the suffix. -/
def BroadShareSum {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (B : Shear c) (L k : ℕ → ℝ) (s : History)
    (u : Amp) (v : ℕ → Amp) (z : Amp) (v' : ℕ → Amp) : Prop :=
  BroadCoefficientError c fun n =>
    let P := broadSharePrimitive C w B (k n) (L n)
    toEnergy c (v' n - P z) -
      (freeFlight (duration s) (toEnergy c (v n - P u)) +
        closingListCoefficient c w completedSectors (newtonCubicContact C w) B (L n) u s)

end QG.Scalar.Dynamics.Radiation
