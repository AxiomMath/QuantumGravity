import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitTimeBlock
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelDefect

/-! The actual compression defect, with a separate weighted L¹ entrance
price and a developed weighted L² mass price. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 1800000 in
theorem exists_eventually_carrierReachedDuhamel_defect_split_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {m : ℕ} (hm : 3 ≤ m)
    {A₀ A J : ℝ} (hA₀ : 0 ≤ A₀) (hA : 0 ≤ A) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (s : ℕ) (Q : ℝ) {μ Hmass Fmax : ℝ},
      0 < μ → 0 ≤ Hmass → 0 ≤ Fmax →
      A₀*μ + C * (A*μ + Hmass * ε ^ (-3/2 : ℝ)) ≤ 1/2 →
      ∀ᶠ n : ℕ in atTop,
      ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
        {E H : ℝ}, 0 ≤ E → 0 ≤ H →
      let Z := configurationSources s n a u
      let B := cylinderMassSource M s Z
      let B₀ := cylinderMassSource M s a
      let D := B - B₀
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      ‖B‖ < 1 →
      carrierDividedCoefficientPrice ε Q m B₀ ≤ ENNReal.ofReal (A₀*μ) →
      (∃ dD : Axis → CylinderL1,
        (∀ i, ⇑(dD i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i D) ∧
        ((fun p => B (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (B p)) ∧
        ModeConjugateSymmetric (fun l k => D (l,k)) ∧
        (∀ i, ModeConjugateSymmetric (fun l k => dD i (l,k))) ∧
        (∀ t x, ‖(evalMode 0 (fun l k => D (l,k)) t x).re‖ ≤ A*μ) ∧
        (∀ i t x, ‖(evalMode 0 (fun l k => dD i (l,k)) t x).re‖ ≤ A*μ) ∧
        carrierRescaledNorm ε m (fun l k => D (l,k)) ≤ ENNReal.ofReal Hmass ∧
        (∀ i, carrierRescaledNorm ε m (fun l k => dD i (l,k)) ≤ ENNReal.ofReal Hmass)) →
      cylinderRealityReflection f = f →
      carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal Fmax →
      carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal (J*(μ+E+H)) →
      carrierDividedRescaledNorm ε Q m
        (cylinderCompressedField P M s n Q a u (.inr (0,j)) - cylinderCut n f) ≤
        ENNReal.ofReal ((2*(A₀+C*A)*J+1) * (μ^2 + μ*(E+H))) := by
  obtain ⟨C,hC,hDef⟩ := exists_eventually_carrierTimeBlock_topDefect_split_le hm
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ s Q μ Hmass Fmax hμ hHmass hFmax hSmall
  filter_upwards [hDef hε hε₁ Q (mul_nonneg hA₀ hμ.le) (mul_nonneg hA hμ.le)
    hHmass hFmax (sq_pos_of_pos hμ) hSmall] with n hn
  intro a u j E H hE hH Z B B₀ D f hB hFixed hMass hReal hF hInst
  obtain ⟨dD,hdD,hBr,hDr,hdDr,hDs,hdDs,hDH,hdDH⟩ := hMass
  refine (hn B B₀ dD hB hFixed hdD hBr hDr hdDr hDs hdDs hDH hdDH f hReal
    (by positivity) hF hInst).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 ≤ μ*(E+H) := by positivity
  nlinarith only [hpos]

end QG.Scalar.Geometry.AuxiliaryPrice
