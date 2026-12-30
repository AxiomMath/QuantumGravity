import QG.Scalar.Scattering.Collision.Generators.FullCollisionClosure
import QG.Scalar.Scattering.PairComparison.PairEvolution

/-! The adjusted pair and both marked families generate the one-step base flow. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

/-- The one-step operator on the exact full data, before adding the uniformly
bounded ordinary part on each energy band. -/
def baseOneStepLift : OneStepCollisionLift x where
  operator := h.baseCoreOperator.toFun
  symmetric := collisionLiftCoreOperator_symmetric _ _ _
  energy := collisionLiftCoreOperator_energy _ _ _
  count := collisionLiftCoreOperator_count_of_upper_step _
    (adjustedPairAndMarksBlock_upper_count A c) _ _
  norm := collisionLiftCoreOperator_norm_le _ _ _

def baseEnergyFamily : EnergyExhaustion.Family x.H ℝ :=
  h.baseOneStepLift.energyFamily

theorem baseEnergyFamily_derivative (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => h.baseEnergyFamily.unitaryGroup t u)
      (Complex.I • h.baseCoreOperator u) 0 :=
  h.baseOneStepLift.evolution_core_derivative u

end FullCollisionCoreBounds

end QG.Scalar.Scattering
