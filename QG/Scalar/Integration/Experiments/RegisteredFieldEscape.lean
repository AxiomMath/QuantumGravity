import QG.Scalar.Integration.Experiments.RegisteredMarkedRotation
import QG.Scalar.Integration.Experiments.RegisteredMarkedEscape
import QG.Scalar.Integration.Placement.RegisteredMarkedClockAction
import QG.Scalar.Integration.Emission.RegisteredPolygonGrid

/-! Volume II, `sp:II:escape-conditions`. Apply the cut tests to all five factors of the
selected family in the order of the physical placement. -/

noncomputable section

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Scattering
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (PolygonCopies)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
    (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "X" => finalCut F p o
local notation "f" => registeredFactors F p o

set_option backward.isDefEq.respectTransparency false in
/-- A single applied clock, including its unused tail, gives the
three tests on the occupied, rotation and placement factors.
The polygon and radial tests use the full mixed shift. -/
theorem fieldEscape
    {J : ℝ} (d : Canonical.BH.HighClock X f J) (E : FieldPrincipalEnclosure d)
    (head : O.Q = (ofClock F p o d).Q P.placement.map)
    {C₀ : ℝ} (copies : PolygonCopies L.generators C₀ N)
    (one : Function.Injective copies.s)
    (grid : ∀ q, let u := copies.s q
      u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight d.s u.1) ∧ ∃ m : ℕ, u.2.2 = m * d.s.ζ u.1)
    (frames : ∀ q, uniformFrames (copies.μ q))
    (poles : ∀ q, (copies.chart q).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) :
    FieldCutEscape X (fieldPlacement f) := by
  have action := markedClockAction F p o d E (Q := O.Q) head
  have displacements := L.fieldCutDisplacements H P action.1
  have inverse := L.inverseClockAction H P action.1
  have admitted := copies.onGrid d.s d.scales one grid frames poles
  have emission := RegisteredEmission.factorCut_of_admitted L.bank admitted
  have h₁ := FieldCutEscape.of_displacement emission
  have h₂ := FieldCutEscape.of_displacement displacements.2
  have h₃ := FieldCutEscape.of_displacement inverse
  have h₄ := FieldCutEscape.of_displacement displacements.1
  have h₅ := FieldCutEscape.of_displacement action.2.1
  exact (((h₁.trans h₂).trans h₃).trans h₄).trans h₅

end QG.Scalar.Integration.Marked.Opening
