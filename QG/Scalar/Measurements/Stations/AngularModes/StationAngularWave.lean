import QG.ScalarModel.ClassicalChart
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularPacket
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRotation

/-! Local oscillations in the two angular coordinates. -/

noncomputable section

open QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A real carrier. The two frequencies may also be sums or differences
of lattice frequencies. Smoothness is used on the signed chart. -/
def stationAngularOsc (l u θ : ℝ) : Function3 := fun x =>
  Real.cos (l * stationAngularCoord x 1 + u * stationAngularCoord x 2 + θ)

/-- Unscaled synthesis, including the fixed smooth Cartesian coefficient. -/
def stationAngularWave {ι : Type} [Fintype ι] (A : Function3) (p : ℝ)
    (m : ι → ℕ × ℕ) (θ a : ι → ℝ) : Function3 := fun x =>
  A x * stationAngularPacket p p m θ a (stationAngularCoord x 1) (stationAngularCoord x 2)

end QG.Scalar.Measurements.Stations
