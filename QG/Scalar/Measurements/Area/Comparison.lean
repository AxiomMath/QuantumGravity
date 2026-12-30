import QG.Scalar.Measurements.Area.Traces.Inverse
import QG.Scalar.Measurements.Area.Synthesis.Upper
import QG.Scalar.Measurements.Area.Marked

/-! The registered inverse requires no auxiliary duality, readback or
mixed entropy assumption. Only the ground tail uses the approximation
of the projected powers by bounded commutant columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Canonical.Null Canonical.AreaSource Boson
open QG.Scalar.Geometry.NativeCoherentAnalytic

variable {c : Constants} {x : Realized c}

/-- Fixed menus on every band. For each admitted letter, the same
inverse gives the source, second variation and uniform mixed lower
bound individually, before any synthesis estimate. -/
theorem fixed_focusing_mixed (w : Field x) (e : Canonical.Background x)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (I : Band) :
    let B := Sky.inverse e I
    FixedMenus w B ∧ ∀ S Y, chosen S Y → B.Admitted Y →
      let D := loss e I (B.test Y) (B.bundle Y)
      MixedCostLower w B S Y ∧ Sourced w I S Y B.test ∧ ContDiffAt ℝ 2 D 0 ∧
        iteratedDeriv 2 D 0 / 2 = coefficient c I Y ∧
        Tendsto (B.areaLoss Y) atTop (𝓝 (coefficient c I Y)) ∧
        ∃ K > (0 : ℝ), Remainder D (coefficient c I Y) K ∧
          ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - coefficient c I Y| ≤ K/L := by
  intro B
  refine ⟨Cone.fixedMenus w B (Sky.inverse e (Cone.enclosureBand I))
    (Sky.inverse_eq e I) hAssigned a T b hBoundary, ?_⟩
  intro S Y hS hY
  exact ⟨(Resolvent.markedOrbit_costWindow w B S a T b hBoundary hAssigned
    (Sky.inverse_eq e I) hS hY.1 (2*I.center) 1 le_rfl).1,
    QG.Scalar.Laboratory.areaSource_focusing_of_admitted_canonical B w hY hS hAssigned a T b hBoundary⟩

/-- The far-tail supplier concerns only the single-letter normalized
projection and precedes the choice of the logarithmic accuracy order. -/
theorem areaSlope_of_whiteApproximation (w : Field x) (e : Canonical.Background x)
    (measured : MeasuredG w c.G)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c)
    (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (upper : ∃ K ≥ (0 : ℝ), ∀ v : x.H.E, (∫⁻ t, ENNReal.ofReal t ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal K * (∫⁻ t, ENNReal.ofReal t ∂x.F.energy.law v))
    (approx : ∀ I S Y, chosen S Y → Y ≠ 0 → ∀ hY : (Sky.inverse e I).Admitted Y,
      Synthesis.WhiteApproximation w (Sky.inverse e I) b S hY) :
    Canonical.AreaSlope w e c.G := by
  have h : x.θ.boundary = a.boundary (sectors x.F) b := by
    rw [Physical.fock_eq a T b hBoundary]
    exact hBoundary
  refine areaSlope_of_markedInverse w e measured hAssigned a T b hBoundary upper
    (Sky.inverse e) (Sky.inverse_eq e) ?_ ?_
  · intro I S Y hS hn hY
    exact (Synthesis.costs_of_whiteApproximation w (Sky.inverse e I)
      (Sky.inverse e (Cone.enclosureBand I)) (Sky.inverse_eq e I) a b h hAssigned hS hY
      (approx I S Y hS hn hY)).2
  · intro I S Y hS _ hY
    exact ((fixed_focusing_mixed w e hAssigned a T b hBoundary I).2 S Y hS hY).1

end QG.Scalar.Measurements.Area
