import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarPairThrough
import QG.Scalar.Fields.Energy.Traces.RegularEnergySignedLocalCovariance

/-! Second derivative of the original three-term white covariance increment. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace QG.Scalar.Fields

open private norm_iteratedFDeriv_two_linear from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarPairThrough

variable {H E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second deterministic covariance derivative costs two copies of the
same shear norm used for the first derivative. -/
theorem signedLocalCovariance_second (U : E →L[ℝ] H →L[ℝ] H) (z : E) :
    let Θ := fun w => signedLocalCovariance (U w)
    ContDiff ℝ 2 Θ ∧ ‖iteratedFDeriv ℝ 2 Θ z‖ ≤ ‖U‖ ^ 2 / 2 := by
  intro Θ
  let A : E →L[ℝ] H →L[ℝ] H := adjoint.toContinuousLinearEquiv.toContinuousLinearMap.comp U
  let Q (w : E) := (U w).comp (A w)
  let T := U + A
  have hA : ‖A‖ ≤ ‖U‖ := by
    refine opNorm_le_bound A (norm_nonneg U) fun w => ?_
    change ‖(U w).adjoint‖ ≤ _
    rw [adjoint.norm_map]
    exact U.le_opNorm w
  have hQ : ContDiff ℝ 2 Q := ((compL ℝ H H H).contDiff.comp U.contDiff).clm_apply A.contDiff
  have hΘ : Θ = (4 : ℝ)⁻¹ • (fun w => T w + Q w) := rfl
  rw [hΘ]
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ 2 (fun w => (4 : ℝ)⁻¹ • (T w + Q w))
    exact (T.contDiff.add hQ).const_smul ((4 : ℝ)⁻¹)
  · rw [iteratedFDeriv_const_smul_apply (T.contDiff.add hQ).contDiffAt]
    change ‖(4 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 ((T : E → H →L[ℝ] H) + Q) z‖ ≤ _
    rw [iteratedFDeriv_add_apply T.contDiff.contDiffAt hQ.contDiffAt,
      norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)⁻¹)]
    have hT : iteratedFDeriv ℝ 2 T z = 0 :=
      norm_eq_zero.mp (norm_iteratedFDeriv_two_linear T z)
    rw [hT, zero_add]
    have hBound := (compL ℝ H H H).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (n := 2) (U.contDiff (n := 2)) (A.contDiff (n := 2)) z le_rfl (norm_compL_le ℝ H H H)
    have hQjet : ‖iteratedFDeriv ℝ 2 Q z‖ ≤ 2 * ‖U‖ * ‖A‖ := by
      simpa [Q, Finset.sum_range_succ, norm_iteratedFDeriv_one, U.fderiv, A.fderiv,
        norm_iteratedFDeriv_two_linear] using hBound
    calc
      _ ≤ (4 : ℝ)⁻¹ * (2 * ‖U‖ * ‖A‖) := mul_le_mul_of_nonneg_left hQjet (by norm_num)
      _ ≤ (4 : ℝ)⁻¹ * (2 * ‖U‖ * ‖U‖) := by gcongr
      _ = _ := by ring

end QG.Scalar.Fields
