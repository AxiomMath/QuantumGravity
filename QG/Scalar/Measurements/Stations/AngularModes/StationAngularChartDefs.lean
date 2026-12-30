import QG.ScalarModel.Observables
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Height and azimuth coordinates for a fixed horizontal sign. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- The point of height `z` and azimuth `φ` in the chart of sign `d`. -/
def stationAngularPoint (d z φ : ℝ) : Space3 :=
  WithLp.toLp 2 ![d * Real.sqrt (1-z^2) * Real.cos φ, d * Real.sqrt (1-z^2) * Real.sin φ, z]

/-- The ray specified by radius, height and azimuth. -/
def stationAngularRay (d : ℝ) (p : Space3) : Space3 :=
  p 0 • stationAngularPoint d (p 1) (p 2)

/-- The radius, normalized height and principal azimuth of a Cartesian point. -/
def stationAngularCoord (x : Space3) : Space3 :=
  WithLp.toLp 2 ![‖x‖, x 2 / ‖x‖, Real.arctan (x 1 / x 0)]

/-- Positive radii, heights away from the poles, and principal azimuths. -/
def stationAngularDomain : Set Space3 :=
  {p | 0 < p 0 ∧ p 1 ∈ Set.Ioo (-1:ℝ) 1 ∧ p 2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)}


end QG.Scalar.Measurements.Stations
