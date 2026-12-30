import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Spatial differentiation in the scaled conformal coordinate. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Iterated derivative with respect to conformal radius, retaining
one power of the relative cell width at each step. -/
def stationCellRate (R f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | l+1 => fun x => R x * deriv (stationCellRate R f l) x

end QG.Scalar.Measurements.Stations
