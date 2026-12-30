import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationIsometry

/-! The common occupation Hilbert sum and its exact finite-count core. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private def lpTwoIsometry {E F : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedAddCommGroup (F n)]
    [∀ n, NormedSpace ℂ (E n)] [∀ n, NormedSpace ℂ (F n)]
    (e : ∀ n, E n →ₗᵢ[ℂ] F n) : lp E 2 →ₗᵢ[ℂ] lp F 2 where
  toFun u := ⟨fun n => e n (u n), memℓp_gen (by
    simpa only [LinearIsometry.norm_map] using (lp.memℓp u).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal))⟩
  map_add' u v := by
    ext n
    exact (e n).map_add _ _
  map_smul' a u := by
    ext n
    exact (e n).map_smul _ _
  norm_map' u := by
    have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← Real.rpow_two, ← ENNReal.toReal_ofNat (n := 2), lp.norm_rpow_eq_tsum hpos]
    exact tsum_congr fun n => congrArg (fun x : ℝ => x ^ (2 : ℝ≥0∞).toReal) ((e n).norm_map (u n))

private def lpTwoIsometryEquiv {E F : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedAddCommGroup (F n)]
    [∀ n, NormedSpace ℂ (E n)] [∀ n, NormedSpace ℂ (F n)]
    (e : ∀ n, E n ≃ₗᵢ[ℂ] F n) : lp E 2 ≃ₗᵢ[ℂ] lp F 2 :=
  LinearIsometryEquiv.ofLinearIsometry (lpTwoIsometry fun n => (e n).toLinearIsometry)
    (lpTwoIsometry fun n => (e n).symm.toLinearIsometry).toLinearMap
    (by ext u n; exact (e n).apply_symm_apply (u n))
    (by ext u n; exact (e n).symm_apply_apply (u n))

/-- Coordinatewise transport identifies the full physical occupation Hilbert
sum on each positive timelike total with the exact common unit-rest sum. -/
def fixedTotalOccupationSumUnitary (P : Four) (hP : P ∈ futureCone) :
    FixedTotalOccupationSum (1, 0) unitOccupationTotal_future ≃ₗᵢ[ℂ] FixedTotalOccupationSum P hP :=
  lpTwoIsometryEquiv fun n => fixedTotalOccupationUnitary n P hP

theorem fixedTotalOccupationSumUnitary_apply (P : Four) (hP : P ∈ futureCone)
    (u : FixedTotalOccupationSum (1, 0) unitOccupationTotal_future) (n : ℕ) :
    fixedTotalOccupationSumUnitary P hP u n = fixedTotalOccupationUnitary n P hP (u n) := rfl

theorem fixedTotalOccupationSumUnitary_symm_apply (P : Four) (hP : P ∈ futureCone)
    (u : FixedTotalOccupationSum P hP) (n : ℕ) :
    (fixedTotalOccupationSumUnitary P hP).symm u n = (fixedTotalOccupationUnitary n P hP).symm (u n) := rfl

/-- Both directions of the common-total transport preserve the exact
finite-occupation condition, with no change of the occupation cutoff. -/
theorem fixedTotalOccupationSumUnitary_finite_iff (P : Four) (hP : P ∈ futureCone)
    (u : FixedTotalOccupationSum (1, 0) unitOccupationTotal_future) :
    fixedTotalOccupationSumUnitary P hP u ∈ fixedTotalFiniteOccupations P hP ↔
      u ∈ fixedTotalFiniteOccupations (1, 0) unitOccupationTotal_future := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change u n = (0 : fixedTotalOccupation n (1, 0) unitOccupationTotal_future)
    apply (fixedTotalOccupationUnitary n P hP).injective
    rw [(fixedTotalOccupationUnitary n P hP).map_zero]
    exact hN n hn
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change fixedTotalOccupationUnitary n P hP (u n) = (0 : fixedTotalOccupation n P hP)
    have hz : u n = (0 : fixedTotalOccupation n (1, 0) unitOccupationTotal_future) := hN n hn
    rw [hz, (fixedTotalOccupationUnitary n P hP).map_zero]

end QG.Scalar.Scattering
