import QG.Scalar.Measurements.Stations.Ward.StationWardLowerEnergy
import QG.Boson.AmpSpace
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

/-! The lower energy bound for a label near the inverse image of a unit point. -/

open QG.ScalarModel QG.Boson QG.Scalar.Fields QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

attribute [local instance] flightFrameTopology

theorem stationWardLabelPrice (c : Constants) {j J : ℕ} (hj : j ≤ J)
    {S L D : ℝ} (hS : 1 ≤ S) {w : Label}
    {W : amplitudeSpace →L[ℝ] amplitudeSpace} (hW : ‖W‖ ≤ D)
    {y : amplitudeSpace} (hy : ‖y‖ = 1)
    (near : ‖amplitudePoint (amplitude_valid c.quantum w) - W y‖ ≤ 1)
    (price : xNorm J (energyData c w) ≤ L * S^(J+1)) :
    xNorm j (energyData c w) ≤ (Real.sqrt c.hbar * (1+D) + L) * S^(j+1) := by
  refine stationWardLowerEnergy c hj hS (D := 1+D) ?_ price
  rw [← ampLp_norm (amplitude_valid c.quantum w)]
  let z := amplitudePoint (amplitude_valid c.quantum w)
  change ‖z‖ ≤ 1+D
  have hSize : ‖W y‖ ≤ D := by
    calc
      ‖W y‖ ≤ ‖W‖ * ‖y‖ := W.le_opNorm y
      _ = ‖W‖ := by rw [hy, mul_one]
      _ ≤ D := hW
  calc
    ‖z‖ = ‖(z - W y) + W y‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - W y‖ + ‖W y‖ := norm_add_le _ _
    _ ≤ 1+D := add_le_add near hSize

end QG.Scalar.Measurements.Stations
