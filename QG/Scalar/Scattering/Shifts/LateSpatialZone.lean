import QG.Scalar.Scattering.Shifts.LateSpatialFormula

/-! The physical margins needed for local secants at an active point.
One exponent dominates the angular, screen and invariant-mass floors. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

abbrev LateSpatialArgs := ℝ × Shell 3 × Shell 2

structure LateSpatialZone (c : Constants) (η : ℝ) (z : LateSpatialArgs) : Prop where
  size : ‖z‖ ≤ c.mass
  energy : η^18 ≤ (total z.2.1).1
  pairEnergy : η^18 ≤ (total z.2.2).1
  recoilEnergy : η^18 ≤ (recoil z.2.1).1
  outgoing : ∀ j, η^18 ≤ ‖z.2.1 j‖
  incoming : ∀ j, η^18 ≤ ‖z.2.2 j‖
  mass : η^18 ≤ invariantMass (total z.2.1)
  pairMass : η^18 ≤ invariantMass (total z.2.2)
  recoilMass : η^18 ≤ invariantMass (recoil z.2.1)
  axis : η^18 ≤ ‖(rest (total z.2.2) (nullVec (z.2.2 0))).2‖
  direction : η^18 ≤ ‖(rest (recoil z.2.1)
    (rest (total z.2.1) (nullVec (z.2.1 0)))).2‖
  mark : η^18 ≤ ‖(rest (total z.2.1) (nullVec (z.2.1 2))).2‖
  nominal : ∀ i, η^18 ≤ ‖(Canonical.HardShift.nominal z.2.1 i).2‖
  soft : ∀ i, η^18 ≤ (Canonical.HardShift.nominal z.2.1 i).1 -
    ⟪(Canonical.HardShift.nominal z.2.1 i).2, unitDirection (z.2.1 2)⟫_ℝ
  rotation : η^18 ≤ 1 + ⟪lateSpatialAxis z.2.2, Canonical.HardShift.direction z.2.1⟫_ℝ
  initial : ∀ j, let S := total z.2.2;
    η^18 ≤ (rest S (boostTo S (restLeg S (lateSpatialAxis z.2.2) j))).1
  middle : ∀ j, let Q := recoil z.2.1;
    η^18 ≤ (boostTo Q (restLeg Q (Canonical.HardShift.direction z.2.1) j)).1
  final : ∀ j, let Q := recoil z.2.1;
    η^18 ≤ (boostTo (total z.2.1)
      (boostTo Q (restLeg Q (Canonical.HardShift.direction z.2.1) j))).1

end QG.Scalar.Scattering
