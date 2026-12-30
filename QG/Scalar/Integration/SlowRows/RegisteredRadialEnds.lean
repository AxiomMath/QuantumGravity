import QG.Scalar.Integration.Placement.RegisteredRadialGraph
import QG.Scalar.Scattering.Radial.RadialProductAssembly
import QG.Scalar.Scattering.UpperClock.Operators.UpperFullCellEnds

/-! Both signed radial ends on the registered field, with the lower angular limit explicit. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation
open QG.Canonical.RadialGroup
open QG.Scalar.Scattering

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

set_option maxHeartbeats 600000 in
/-- The upper-cell theorem discharges the upper end on the exact registered factorization
of the full signed generator. -/
theorem registeredRadialEnds_of_lowerAngularLimit
    {B : Packets (finalCut F p o)} {A : CollisionData}
    (R : QG.Canonical.RadialProduct.Data B A (registeredFactors F p o))
    (g : GeneratorLaw B A true) (h : FullCollisionCoreBounds B A)
    (hGraph : ∀ out, R.EndGraphBounds out)
    (hLower : ∀ out, let phase : ℝ := if out then -1/2 else 1/2
      translates (finalCut F p o) (R.low.insert.run 1) out
        (QG.Canonical.RadialProduct.collisionOn
          (QG.Canonical.LowerClock.low (finalCut F p o) (c.mass * R.M.B))
          (collision (finalCut F p o) phase))) :
    RadialEnds (registeredFactors F p o) :=
  R.radialEnds_of_generator g hGraph hLower (fun out => R.upper.insert_translates_fullPrescribed g h out)

end QG.Scalar.Integration
