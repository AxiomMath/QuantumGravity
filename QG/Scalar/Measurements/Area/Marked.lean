import QG.Scalar.Measurements.Area.Assembly
import QG.Scalar.Measurements.Area.Traces.Enclosed

/-! The canonical exit on the marked family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Canonical.Null Boson

variable {c : Constants} {x : Realized c}

/-- The auxiliary band comes from the same family before any menu,
species or probability is chosen. -/
theorem areaSlope_of_markedInverse (w : Field x) (e : Canonical.Background x)
    (measured : MeasuredG w c.G)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c)
    (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (upper : ∃ K ≥ (0 : ℝ), ∀ v : x.H.E, (∫⁻ t, ENNReal.ofReal t ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal K * (∫⁻ t, ENNReal.ofReal t ∂x.F.energy.law v))
    (B : ∀ I, FlatInverse e Barriers.modes I)
    (hB : ∀ I, (B I).inverse = (Cone.markedModeInverse c I).inverse)
    (high : ∀ I S Y, chosen S Y → Y ≠ 0 → (B I).Admitted Y → GroundCostUpper w (B I) S Y)
    (low : ∀ I S Y, chosen S Y → Y ≠ 0 → (B I).Admitted Y → MixedCostLower w (B I) S Y) :
    Canonical.AreaSlope w e c.G :=
  areaSlope_of_intervalCosts w e measured hAssigned a T b hBoundary upper B
    (fun I => Cone.intervalCost_finite w (B I) (B (Cone.enclosureBand I)) (hB I)
      hAssigned a T b hBoundary) high low

end QG.Scalar.Measurements.Area
