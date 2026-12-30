import QG.Scalar.Scattering.Shifts.FieldShiftCompletion
import QG.Scalar.Scattering.Transport.FieldRowProjection
import QG.Scalar.Scattering.Transport.FieldBindingLevels

/-! The displacement of the physical binding unitary has a cut action. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Scattering

open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : QG.Scalar.Binding.FixedCompression.Inputs p x j) (S : QG.Scalar.Binding.BindingPhysicalSource.MovingSymmetries G)
  (h : QG.Scalar.Binding.BindingFirstCopies.HeadVacancyOrthogonal G)

/-- The fixed projection supplies the heads of the first shift, and the assigned
shift already has a cut action on all its levels. -/
theorem FieldCutAction.physicalBinding :
    FieldCutAction x (unitaryOp (QG.Scalar.Binding.BindingPhysicalChains.unitary G S h) - 1) := by
  let A := QG.Scalar.Binding.BindingPhysicalChains.inputs G S h
  have hFirst := FieldCutAction.shiftLevels A.first G.fixed
    (QG.Scalar.Binding.BindingChainAssembly.first_head_sum A) (FieldCutAction.fixedInput G)
    (FieldCutAction.of_firstLevels G S h)
  exact FieldCutAction.of_shifts G.fixed A.head (fixedProjection G) A.headNorm
    A.first A.assigned A.firstIntertwining A.assignedIntertwining
    (QG.Scalar.Binding.BindingChainAssembly.first_head_sum A) (QG.Scalar.Binding.BindingChainAssembly.assigned_head_sum A)
    hFirst (FieldCutAction.of_assignedLevels G S h)

example : FieldCutEscape x (QG.Scalar.Binding.BindingPhysicalChains.unitary G S h) :=
  FieldCutEscape.of_displacement (FieldCutAction.physicalBinding G S h)

end QG.Scalar.Scattering
