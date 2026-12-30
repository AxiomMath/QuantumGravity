import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredWaitPrefix
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel
import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Integration.Placement.RegisteredFixedCopy
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperInverse

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition QG.Approximation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The zero-date return transfers the two mixed graph bounds from the
literal inverse factors to the restricted registered cut. -/
theorem response_registered_inverse_mixed {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {packets : Packets (QG.Scalar.Integration.finalCut F p o)} {collision : CollisionData}
    (R : QG.Canonical.RadialProduct.Data packets collision (QG.Scalar.Integration.registeredFactors F p o))
    (hEnd : R.EndGraphBounds false)
    (hRegular : QG.Scalar.Integration.PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.regular.map.symm univ
      (23/15) (23/15)) {K : ℝ} (hK : 0 ≤ K)
    (hInverse : ∀ v y : completedHilbert.E,
      Graph ((elementaryInputs c).witness.F.energy.power (23/15)) v y →
      let u := F.binding.map.symm (F.placement.map.symm v)
      QG.Scalar.Integration.RegisteredHead.Mixed c (F.emission.map.symm (F.occupied.map.symm (F.clockRotation.map u)))
        (K * ‖y‖)) :
    ResponseInverseMixed (D.final F p o) completedSectors := by
  let x := QG.Scalar.Integration.finalCut F p o
  let f := QG.Scalar.Integration.registeredFactors F p o
  have hInitial (v y : completedHilbert.E) :
      let pre := f.regular.symm (f.particle.symm v)
      let u := f.binding.symm (f.placement.symm pre)
      let out := f.emission.symm (f.occupied.symm (f.clockRotation u))
      Graph (x.F.energy.power (23/15)) pre y → QG.Scalar.Integration.RegisteredHead.Mixed c out (K * ‖y‖) := by
    intro pre u out hy
    exact hInverse pre y hy
  obtain ⟨C, hC, hReturn⟩ := response_registered_wait_return_of_inverse p o R hEnd hRegular hK hInitial
  refine ⟨C, hC, fun v y hy => ?_⟩
  have hZero := hReturn 0 v y hy
  change QG.Scalar.Integration.RegisteredHead.Mixed c (x.J.symm (x.wait 0 (x.energyMap.symm v))) (C * ‖y‖) at hZero
  rw [marked_wait_zero x] at hZero
  exact hZero

end QG.Scalar.Fields
