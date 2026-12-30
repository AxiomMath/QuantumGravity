import QG.Scalar.Dynamics.Radiation.Counting.LargeConeEnergyDensity
import QG.Scalar.Geometry.Dirichlet.Descent
import QG.Geometry.Constraints.Clifford

/-! Quartic scaling of the momentum term in the Witten boundary identity. -/

noncomputable section

open Matrix

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry
open private endpoint_flux_smul from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

set_option autoImplicit false

theorem cone_boundary_scaling (c : Constants) (z : Label) (u : Spinor) (t : ℝ) :
    c.gamma / 4 * (∑ i, momentum3 (t • z) i * spinPair (t • u) (pauli i) (t • u)) =
      t ^ 4 * (c.gamma / 4 * (∑ i, momentum3 z i * spinPair u (pauli i) u)) := by
  have hMomentum : momentum3 (t • z) = t ^ 2 • momentum3 z := by
    rw [← cone_label_flux c (t • z), energyData_smul, endpoint_flux_smul, cone_label_flux]
  have hSpin (i : Axis) : spinPair (t • u) (pauli i) (t • u) =
      t ^ 2 * spinPair u (pauli i) u := by
    simp only [spinPair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hSum :
      (∑ i, momentum3 (t • z) i * spinPair (t • u) (pauli i) (t • u)) =
        t ^ 4 * ∑ i, momentum3 z i * spinPair u (pauli i) u := by
    rw [hMomentum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSpin]
    change (t ^ 2 * momentum3 z i) * (t ^ 2 * spinPair u (pauli i) u) = _
    ring
  rw [hSum]
  ring

end QG.Scalar.Dynamics.Radiation
