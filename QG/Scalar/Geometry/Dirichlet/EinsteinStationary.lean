import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Geometry.Dirichlet.ResidualLinear
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy

/-! The nonlinear Einstein equation for the auxiliary slots on the strong
phase space. The linearized inverse acts on the same dual as the analytic
residual. The physical stationary class and energy use a common ball. -/

noncomputable section
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option synthInstance.maxSize 2048

/-- The stationary graph and canonical reduced energy exist for every
choice of the physical constants. -/
theorem stationaryEnergy_exists (c : Constants) : Nonempty (StationaryEnergy c) := by
  obtain ⟨F, hF, hz, hlinear, htest⟩ := representedResidual c
  exact stationaryEnergy_of_represented c F hF hz
    (residualLinearization c F hlinear) htest (fieldRateCoefficient c)

/-- Fix the graph once so subsequent constructions share its auxiliary
fields, inverse bound and energy on the same domain. -/
def einsteinStationary (c : Constants) : StationaryEnergy c :=
  Classical.choice (stationaryEnergy_exists c)

end QG.Scalar.Geometry.Dirichlet
