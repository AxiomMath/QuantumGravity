import QG.Scalar.Measurements.Area.DyadicPairs

/-! Theorem 8 on the assigned law with the physical shear, the common
upper energy form and the measured Newton constant. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Area

open ScalarModel Boson

variable {c : Constants} {x : Realized c}

/-- The inverse is Sky.inverse on Barriers.modes. The order of the
band, menu, layer and divided-prior quantifiers is that of AreaSlope. -/
theorem areaSlope (w : Field x) (e : Canonical.Background x)
    (measured : MeasuredG w c.G)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = (lateShear c).boundary T b)
    (upper : ∃ K ≥ (0 : ℝ), ∀ v : x.H.E, (∫⁻ t, ENNReal.ofReal t ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal K * (∫⁻ t, ENNReal.ofReal t ∂x.F.energy.law v)) :
    Canonical.AreaSlope w e c.G :=
  areaSlope_of_infraredPairs w e measured hAssigned (lateShear c) T b hBoundary upper
    (lateShear_infraredPairs c b)

end QG.Scalar.Measurements.Area
