import QG.Scalar.Laboratory.Paths.PathCutEnergy
import QG.Scalar.Integration.Placement.RegisteredPlacedInverse

/-! The first inverse graph for the actual final cut. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson QG.Approximation QG.Spectral
open private powerOrder_trans physicalInverseOrder from QG.Scalar.Integration.Placement.RelativeOrders
open private cancel_principal from QG.Scalar.Integration.Placement.RegisteredPlacedInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants}

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy

/-- The placement takes the first graph to order five-sixths. The
registered late inverse then takes that graph to the free half graph. -/
theorem pathFirstInverse_of_late {F : FactorFamily (elementaryBoundary c)}
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) (g : QG.Scalar.Integration.RegisteredLateGrowth F)
    (hr : QG.Scalar.Integration.PowerOrderOn E F.radial.map.symm univ 1 1)
    (hz : QG.Scalar.Integration.PowerOrderOn E F.regular.map.symm univ 1 1)
    (hv : QG.Scalar.Integration.PowerOrderOn E F.placement.map.symm univ 1 (5/6)) :
    PathFirstInverse (QG.Scalar.Integration.finalCut F p o) := by
  have hLate := QG.Scalar.Integration.CutGrowth.raised (q := (1/2 : ℝ)) g.finalInverse
    (elementaryBoundary c).free.positive (by norm_num)
  rw [show QG.Scalar.Integration.lateInverseOrder (1/2) = (5/6 : ℝ) by norm_num [QG.Scalar.Integration.lateInverseOrder]] at hLate
  apply physicalInverseOrder (MapLaws.energyTransport F.maps)
  exact cancel_principal F (QG.Scalar.Integration.finalLateMap F) hr hz (powerOrder_trans hv hLate)

end QG.Scalar.Laboratory
