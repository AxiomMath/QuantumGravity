import QG.Scalar.Laboratory.Newton.Shear.NewtonShearHamiltonian
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight

/-! The rotated strong shear derivative along a smooth free flight. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Laboratory (newton_free_flight_hasDerivAt newton_shear_hamiltonian)
open private flightTwo flightTwo_hasDerivAt flightTwo_vectorField
  from QG.Scalar.Fields.Peierls.WaitSecondVariation

set_option autoImplicit false

/-- In the rotating frame, the shear derivative is the negative free speed
of the sum of the shear and the adjoint correction. -/
theorem broad_response_shear {c : Constants} {x : Amp} (hx : SmoothEnergy x) (T s : ℝ) :
    let p (r : ℝ) := coordinates 2 (freeFlight r x)
    let B := trialEinsteinStrongShear c
    let A := trialEinsteinStrongAdjoint c
    HasDerivAt (fun r => flightTwo (T-r) (B (p r) (p r)))
      (-(flightSpeed (T-s) (B (p s) (p s) + A (p s) (p s)))) s := by
  intro p B A
  let y := freeFlight s x
  let v := coordinates 2 (vectorField y)
  have hy : X 2 y := freeFlight_X s (hx 2)
  have hv : X 2 (vectorField y) :=
    (vectorField_bound_of_spatial 2 (fun j => (spatialAxis_bound 2 j (freeFlight_X s (hx 3))).1)).1
  obtain ⟨G, hG, hcoord, hVG, hvelocity⟩ := newton_shear_hamiltonian c y hy hv
  change coordinates 2 G = p s - A (p s) (p s) at hcoord
  change coordinates 2 (vectorField G) = v + B v (p s) + B (p s) v at hvelocity
  have hp : HasDerivAt p v s := newton_free_flight_hasDerivAt hx 2 s
  have hshear : HasDerivAt (fun r => B (p r) (p r)) (B v (p s) + B (p s) v) s := by
    simpa only [zero_apply, zero_add] using
      ((hasDerivAt_const s B).clm_apply hp).clm_apply hp
  have hrotate :
      flightTwo (T-s) (B v (p s) + B (p s) v) = -(flightSpeed (T-s) (A (p s) (p s))) := by
    have hdifference :
        B v (p s) + B (p s) v = coordinates 2 (vectorField G) - coordinates 2 (vectorField y) := by
      rw [hvelocity]
      change B v (p s) + B (p s) v = v + B v (p s) + B (p s) v - v
      abel
    rw [hdifference, map_sub, flightTwo_vectorField (T-s) hG hVG,
      flightTwo_vectorField (T-s) hy hv, hcoord, map_sub]
    change flightSpeed (T-s) (p s) - flightSpeed (T-s) (A (p s) (p s)) -
      flightSpeed (T-s) (p s) = _
    abel
  have hpart : HasDerivAt (fun r => flightTwo (T-r)) (-flightSpeed (T-s)) s := by
    simpa only [Function.comp_def, zero_sub, neg_one_smul] using
      (flightTwo_hasDerivAt (T-s)).scomp s ((hasDerivAt_const s T).sub (hasDerivAt_id' s))
  simpa only [neg_apply, hrotate, map_add, neg_add] using
    hpart.clm_apply hshear

end QG.Scalar.Dynamics.Radiation
