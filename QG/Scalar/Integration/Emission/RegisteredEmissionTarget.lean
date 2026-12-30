import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalEmissionHeads

/-! The entire mixed dyad, including the radial defect, is carried
onto its prescribed target by the completed emission unitary. -/

noncomputable section

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs completion factorUnitary physicalLevels)
open QG.Scalar.Microscopic.PhysicalSecondColumns (dyad)
open QG.Scalar.Microscopic.PhysicalEmissionHeads (dyadLevels dyadLevel_project)
open private below from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompletion

set_option autoImplicit false
set_option maxHeartbeats 500000

theorem registeredEmissionTarget {c : Constants} {x : Realized c}
    {S : PhysicalSources x} (E : FactorInputs S) (j : ℕ)
    (h : (physicalLevels S true).level 0 j * E.head = E.head * dyad E j) :
    (physicalLevels S true).level 0 j = pullOp (factorUnitary E).symm (dyad E j) := by
  let U := unitaryOp (factorUnitary E)
  let V := unitaryOp (factorUnitary E).symm
  let T := (physicalLevels S true).level 0 j
  let P := dyad E j
  have hP : P * E.enclosure = P := below (dyadLevels E.source) E.enclosure E.sourceSum j
  have hp : IsSelfAdjoint P := (dyadLevel_project E.source 0 j).1
  have hs : E.enclosure * P = P := by
    simpa only [star_mul, hp.star_eq, E.enclosureProjection.isSelfAdjoint.star_eq] using
      congrArg star hP
  have hv : U * E.enclosure = E.head := QG.Scalar.Binding.BindingCompletion.operator_fixed (completion E)
  have ht : U * E.enclosure * V = E.head * E.head.adjoint :=
    QG.Scalar.Binding.BindingCompletion.target_projector (completion E)
  change T = U * P * V
  calc
    T = T * (E.head * E.head.adjoint) := (below (physicalLevels S true) _ E.targetSum j).symm
    _ = T * (E.head * V) := by rw [← ht, hv]
    _ = E.head * P * V := by rw [← mul_assoc, show T * E.head = E.head * P from h]
    _ = U * P * V := by rw [← hv, mul_assoc U E.enclosure, hs]

end QG.Scalar.Integration
