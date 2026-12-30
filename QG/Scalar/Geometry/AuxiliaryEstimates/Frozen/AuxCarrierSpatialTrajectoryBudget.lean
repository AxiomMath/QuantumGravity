import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialRateSup
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTrajectory

/-! The pointwise signed column estimates control the full reached
spatial rate appearing in the coupled mean budget. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem carrierReachedSpatialRate_le_of_signed_columns (n : ℕ) (u : CylinderReducedState)
    (B : ℝ → ℝ) {t μ Q C₀ C₁ C₂ K T L : ℝ}
    (hμ : 0 ≤ μ) (hQ : 0 ≤ Q) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hB : ∀ y ∈ Ι 0 t, 0 ≤ B y) :
    let U := (C₀ + C₁ * T) * μ + C₂ * Q * μ * ∫ τ in Ι 0 t, B τ
    (∀ (j : ReducedComponent) (i : Axis) (x : Space3) (θ : ℝ),
      let D := cylinderCutDerivative 0 n i
      |(cylinderCutReadout n 0 θ x (D (u (.inr (0,j))))).re| ≤ (1 + 2 * K) * U ∧
      |(cylinderCutReadout n 0 θ x (D (u (.inr (((2 : Axis).succ),j))))).re| ≤ 2 * U) →
    (∀ (j : ReducedComponent) (a i : Axis) (x : Space3) (θ : ℝ), a ≠ 2 →
      |(cylinderCutReadout n 0 θ x (cylinderCutDerivative 0 n i (u (.inr (a.succ,j))))).re| ≤ L * μ) →
    let P := max (1 + 2 * K) 2
    carrierReachedSpatialRate n u ≤
      max (P * (C₀ + C₁ * T)) L * μ + (P * C₂) * Q * μ * ∫ τ in Ι 0 t, B τ := by
  intro U hLong hTr P
  let I := ∫ τ in Ι 0 t, B τ
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_uIoc hB
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hP : 0 ≤ P := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)
  have hMain : P * U ≤ max (P * (C₀ + C₁ * T)) L * μ + (P * C₂) * Q * μ * I := by
    calc
      _ = (P * (C₀ + C₁ * T)) * μ + (P * C₂) * Q * μ * I := by dsimp only [U,I]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ) le_rfl
  have hRest : L * μ ≤ max (P * (C₀ + C₁ * T)) L * μ + (P * C₂) * Q * μ * I :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ).trans
      (le_add_of_nonneg_right (by positivity))
  apply carrierReachedSpatialRate_le n u
  rintro i ⟨b,j⟩ x θ
  induction b using Fin.cases with
  | zero => exact ((hLong j i x θ).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hU)).trans hMain
  | succ b =>
    by_cases hb : b = 2
    · subst b
      exact ((hLong j i x θ).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hU)).trans hMain
    · exact (hTr j b i x θ hb).trans hRest

end QG.Scalar.Geometry.AuxiliaryPrice
