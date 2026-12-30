import QG.Scalar.Measurements.Area.Rare

/-! The area exit with the three interval estimates exposed on the same band family. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Boson Canonical.Null

variable {c : Constants} {x : Realized c}

/-- The physical upper form is on all vectors, with the actual field
identification. The three estimates precede the choices of
frames and menus. -/
theorem areaSlope_of_intervalCosts (w : Field x) (e : Canonical.Background x)
    (measured : MeasuredG w c.G)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c)
    (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (upper : ∃ K ≥ (0 : ℝ), ∀ v : x.H.E, (∫⁻ t, ENNReal.ofReal t ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal K * (∫⁻ t, ENNReal.ofReal t ∂x.F.energy.law v))
    (B : ∀ I, FlatInverse e Barriers.modes I)
    (finite : ∀ I S Y, chosen S Y → smoothList Y I.range →
      ∀ L > (0 : ℝ), ∀ σ ω, displaced w (B I) L Y σ → (∀ A, ω.read A = ev x.o A) →
        intervalCost (intervalAlgebra w (B I) S L) σ ω < ⊤)
    (high : ∀ I S Y, chosen S Y → Y ≠ 0 → (B I).Admitted Y → GroundCostUpper w (B I) S Y)
    (low : ∀ I S Y, chosen S Y → Y ≠ 0 → (B I).Admitted Y → MixedCostLower w (B I) S Y) :
    Canonical.AreaSlope w e c.G := by
  have fixed (I : Band) : FixedMenus w (B I) :=
    fixedMenus_of_intervalCost w (B I) hAssigned a T b hBoundary (finite I)
  refine areaSlope_of_fixedMenus w e measured B fixed ?_
  intro I Y hne hY S hS
  exact rarePrior_of_intervalCosts (fixed I) hY hne hS hAssigned a T b hBoundary upper
    (high I S Y hS hne hY) (low I S Y hS hne hY)

end QG.Scalar.Measurements.Area
