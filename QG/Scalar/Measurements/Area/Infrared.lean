import QG.Scalar.Measurements.Area.Synthesis.SlotFamily
import QG.Scalar.Measurements.Area.Comparison

/-! Reduction to simultaneous physical pairs. The exponent and threshold
precede the choice of scale, number of slots and the two target vectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Canonical.Null Canonical.AreaSource Boson Exterior Synthesis
open QG.Scalar.Geometry.NativeCoherentAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants} {x : Realized c}

def HasInfraredPairs (a : Shear c) (b : WhiteBasis) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ ∀ᶠ u : ℝ in atTop, ∀ L ≥ (1 : ℝ), ∀ hL : 0 < L,
    1+Real.log L ≤ u → ∀ k : ℕ, (k : ℝ) ≤ u →
    ∀ y₀ y₁ : realFrameSpace, ‖y₀‖ ≤ 1 → ‖y₁‖ ≤ 1 →
      whiteInfraredCut u y₀ = y₀ → whiteInfraredCut u y₁ = y₁ →
      (∀ j, u < (j.degree : ℝ) → whiteRadialEquiv y₀ j = 0 ∧ whiteRadialEquiv y₁ j = 0) →
      InfraredPairs a b q hL u k y₀ y₁

theorem areaSlope_of_infraredPairs (w : Field x) (e : Canonical.Background x)
    (measured : MeasuredG w c.G)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c)
    (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (upper : ∃ K ≥ (0 : ℝ), ∀ v : x.H.E, (∫⁻ t, ENNReal.ofReal t ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal K * (∫⁻ t, ENNReal.ofReal t ∂x.F.energy.law v))
    (pairs : HasInfraredPairs a b) : Canonical.AreaSlope w e c.G := by
  have h : x.θ.boundary = a.boundary (sectors x.F) b := by
    rw [Physical.fock_eq a T b hBoundary]
    exact hBoundary
  obtain ⟨q,hq,hp⟩ := pairs
  apply areaSlope_of_whiteApproximation w e measured hAssigned a T b hBoundary upper
  intro I S Y _ _ hY
  exact whiteApproximation_of_infrared_pairs w (Sky.inverse e I) (Sky.inverse_eq e I)
    S a b h hY q hq hp

end QG.Scalar.Measurements.Area
