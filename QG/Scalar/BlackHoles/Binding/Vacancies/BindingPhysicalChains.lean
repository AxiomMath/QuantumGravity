import QG.Scalar.BlackHoles.Binding.Vacancies.BindingAssignedCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFirstCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInstallation

/-! The physical first and assigned copies give both complete binding chains. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Binding.BindingPhysicalChains

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : FixedCompression.Inputs p x j) (S : BindingPhysicalSource.MovingSymmetries G)
  (h : BindingFirstCopies.HeadVacancyOrthogonal G)

/-- The two chains use the actual row and strip sources at every depth. The
fixed-head orthogonality is available uniformly above a floor chosen before
the moving projection. -/
def data : BindingPhysicalLevels.Data G where
  head := BindingAssignedCopies.head G S
  headNorm := BindingAssignedCopies.headNorm G S
  firstNext := BindingFirstCopies.firstNext G S
  assignedNext := BindingAssignedCopies.next G S
  firstOrthogonal := BindingFirstCopies.firstOrthogonal G S h
  assignedOrthogonal := BindingAssignedCopies.orthogonal G S
  firstActions := BindingFirstCopies.firstActions G S
  assignedActions := BindingAssignedCopies.actions G S
  firstReads := BindingFirstCopies.firstReads G S
  assignedReads := BindingAssignedCopies.patchSum G S

/-- Closed projections, partial shifts, and the physical patch support for
both chains. -/
abbrev inputs : BindingChainAssembly.Inputs G :=
  BindingPhysicalLevels.inputs (data G S h)

/-- The unitary given by the two physical unilateral chains. -/
abbrev unitary : Unitary x.H x.H :=
  BindingChainAssembly.unitary (inputs G S h)

theorem exactBinSupport :
    BindingCompletionGraph.ExactBinSupport G (inputs G S h).head :=
  BindingAssignedCopies.exactBinSupport G S

theorem equivariant : x.θ.boundary.symmetry.equivariant (unitary G S h) :=
  BindingEquivariance.equivariant (inputs G S h)
    (BindingEquivariance.assigned_head_actions G S)

end QG.Scalar.Binding.BindingPhysicalChains
