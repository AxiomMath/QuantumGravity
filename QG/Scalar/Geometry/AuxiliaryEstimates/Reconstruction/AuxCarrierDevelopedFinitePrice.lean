import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFiniteSlabSourceBudget

/-! The finite Fourier consequences of the checked uncut comparison.
The entrance configuration stays in mode L¹, allowing its Newton tail. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

variable {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
  {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
  (U : CarrierUncutEvolution c P M Q ρ a v₀)

private theorem cylinderRepresentative_measurable (v : CylinderL2) (l : ℤ) :
    Measurable (fun ξ => v (l,ξ)) :=
  (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)

/-- A single finite bound for the order-s Fourier prices of every component
of the actual uncut state on the closed signed comparison interval. -/
theorem CarrierUncutEvolution.uniform_stateModePrices {s : ℕ} (hs : s ≤ 3) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ b,
      let f : ModeDensity := fun l ξ => U.state t b (l,ξ)
      max (modeSourceNorm s 1 f) (modeSourceNorm s 2 f) ≤ B := by
  obtain ⟨K, hK, hPrice⟩ := exists_developedSource_cylinderL2_constant
  obtain ⟨H, hH, hState⟩ := U.state_high
  refine ⟨K * H, ENNReal.mul_lt_top hK hH, fun t ht b => ?_⟩
  exact (hPrice s (cylinderRepresentative_measurable (U.state t b))).trans
    (mul_le_mul_right ((eLpNorm_weightedCylinder_mono (s + 2) 5 (by omega)
      (U.state t b)).trans (hState t ht b)) K)

/-- Every rate in the first jet has the corresponding finite envelope
moments. The time derivative of the state has both Fourier prices at order zero. -/
theorem CarrierUncutEvolution.finite_stateMoments {s n : ℕ} (hsn : s + n ≤ 3)
    {t : ℝ} (ht : t ∈ Icc (-ρ) ρ) (b : ReducedState) :
    let f : ModeDensity := fun l ξ => U.state t b (l,ξ)
    sourceMoment s 1 envelopeFrequency f n < ∞ ∧
      sourceMoment s 2 envelopeFrequency f n < ∞ := by
  obtain ⟨H, hH, hState⟩ := U.state_high
  exact developedSource_moment_finite_of_cylinderL2 s n
    (cylinderRepresentative_measurable (U.state t b))
    (((eLpNorm_weightedCylinder_mono (s+n+2) 5 (by omega) (U.state t b)).trans
      (hState t ht b)).trans_lt hH)

theorem CarrierUncutEvolution.uniform_derivativeModePrices :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ b,
      let f : ModeDensity := fun l ξ => U.derivative t b (l,ξ)
      max (modeSourceNorm 0 1 f) (modeSourceNorm 0 2 f) ≤ B := by
  obtain ⟨K, hK, hPrice⟩ := exists_developedSource_cylinderL2_constant
  obtain ⟨H, hH, hDerivative⟩ := U.derivative_high
  refine ⟨K * H, ENNReal.mul_lt_top hK hH, fun t ht b => ?_⟩
  exact (hPrice 0 (cylinderRepresentative_measurable (U.derivative t b))).trans
    (mul_le_mul_right (hDerivative t ht b) K)

/-- The full configuration retains the entrance's Fourier price. Only the
increment uses cylindrical L². -/
theorem CarrierUncutEvolution.uniform_configurationModePrices {s : ℕ} (hs : s ≤ 3) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ j,
      modeSourceNorm s 1 (sourceDensity 2 (a j) + fun l ξ => U.state t (.inl j) (l,ξ)) ≤
        modeSourceNorm s 1 (sourceDensity 2 (a j)) + B := by
  obtain ⟨B, hB, hState⟩ := U.uniform_stateModePrices hs
  exact ⟨B, hB, fun t ht j => (modeSourceNorm_add_le s le_rfl _ _).trans
    (add_le_add_right ((le_max_left _ _).trans (hState t ht (.inl j))) _)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
