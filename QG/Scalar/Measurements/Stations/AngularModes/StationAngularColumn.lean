import QG.ScalarModel.NullProfiles

/-! Angular coefficients of the compact odd gravitational potential. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Angular part of the canonical odd read. The N⁻² normalization, when
used, is included in the potential g. -/
def stationOddColumn (H : Harmonics) (g : Function3) (j : ModeIndex) : ℝ :=
  if j.type = .odd then readScalar H j g * Real.sqrt (angular j * (angular j - 2)) else 0

/-- Separated slot on the fixed affine coordinate. -/
def stationColumnProfile (v : ModeIndex → ℝ) (f : ℝ → ℝ) : Profile :=
  fun j t => v j * f t

end QG.Scalar.Measurements.Stations
