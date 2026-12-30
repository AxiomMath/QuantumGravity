import QG.Canonical.BlackHoles.Aperture

/-! Dates for growing the complete angular lists. On the log-mass scale,
each change of radius precedes the opening of the next multiplet. -/

noncomputable section
open QG.ScalarModel.BH

namespace QG.Scalar.Barriers

def apertureStart (n : ℕ) := Real.exp (4*((n:ℝ)+1)^2)
def apertureJoin (n : ℕ) := Real.exp (4*((n:ℝ)+1)^2 + 1)

end QG.Scalar.Barriers
