import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTests

/-! Compare inverse clock tests on the same incident sections before
restricting the recovered clock to the last old cell. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Evaporation.ClockTests

section AppliedInverse

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- Test the inverse of the actual isometric output on the ideal outgoing
column. The result is valid for the full output space, including defect
sectors. A subsequent physical restriction may only reduce the budget. -/
theorem appliedInverse_le (actual : H →ₗᵢ[ℂ] K) (read : H →L[ℂ] L)
    (hread : ‖read‖ ≤ 1) (incident : H) (ideal : K) :
    ‖read (actual.toContinuousLinearMap.adjoint ideal) - read incident‖ ≤
      ‖actual incident - ideal‖ := by
  let T := actual.toContinuousLinearMap
  have hunit : T.adjoint (actual incident) = incident :=
    DFunLike.congr_fun (T.isometry_iff_adjoint_comp_self.mp actual.isometry) incident
  have hnorm : ‖T.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact actual.norm_toContinuousLinearMap_le
  have hsub : T.adjoint ideal - incident = T.adjoint (ideal - actual incident) := by
    rw [map_sub, hunit]
  change ‖read (T.adjoint ideal) - read incident‖ ≤ _
  rw [← map_sub, hsub, norm_sub_rev (actual incident) ideal]
  calc
    _ ≤ ‖read‖ * ‖T.adjoint (ideal - actual incident)‖ := read.le_opNorm _
    _ ≤ ‖T.adjoint (ideal - actual incident)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hread
    _ ≤ ‖T.adjoint‖ * ‖ideal - actual incident‖ := T.adjoint.le_opNorm _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hnorm

/-- Allow a separate error in the calibrated ideal recovered label. This
also applies to the map into the last old cell. -/
theorem calibratedInverse_le (actual : H →ₗᵢ[ℂ] K) (read : H →L[ℂ] L)
    (hread : ‖read‖ ≤ 1) (incident : H) (ideal : K) (target : L) :
    ‖read (actual.toContinuousLinearMap.adjoint ideal) - target‖ ≤
      ‖actual incident - ideal‖ + ‖read incident - target‖ := by
  calc
    _ ≤ ‖read (actual.toContinuousLinearMap.adjoint ideal) - read incident‖ +
        ‖read incident - target‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle _ _ _
    _ ≤ _ := add_le_add (appliedInverse_le actual read hread incident ideal) le_rfl

end AppliedInverse

/-- A single forward budget pays the squared inverse test whenever the
calibration is exact. All columns are evaluated on the same mixer draw. -/
theorem inverseLoss_le_of_forward {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure QG.ScalarModel.Mat3} {fibre : ClockTest → QG.ScalarModel.Hilbert}
    (D : ClockTests Ω μ fibre) (ν : Measure Ω) (forward inverse : ClockTest)
    (hnorm : ∀ᵐ ω ∂ν, ‖D.actual inverse ω - D.ideal inverse ω‖ ≤
      ‖D.actual forward ω - D.ideal forward ω‖) :
    (∫⁻ ω, ENNReal.ofReal (D.loss inverse ω) ∂ν) ≤
      ∫⁻ ω, ENNReal.ofReal (D.loss forward ω) ∂ν := by
  apply lintegral_mono_ae
  filter_upwards [hnorm] with ω h
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)

end QG.Scalar.Evaporation.ClockTests
