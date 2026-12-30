import QG.Scalar.Integration.Calibration.RegisteredCalibrationBranch
import QG.Scalar.Geometry.MassVariation.MassRayScale

/-! The finite weighted covariance cost of the registered native split. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof
  (covarianceDifference_directionBound covarianceDifference_totalWeight)

set_option autoImplicit false

/-- The native difference has zero weights and zero weighted cost at a blank entrance. -/
theorem nativeCalibration_blank_covariance
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) (p : Prior) (a : ℝ) (n : ℕ)
    (iso : normAmp (A.y a) = 0 →
      ∀ f, Amplitude f → normAmp ((A.tangent a p.date).direct f) = normAmp f)
    (reg : normAmp (A.y a) ≠ 0 → ∀ i : Fin (p.count n),
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e i))))
    (hBlank : normAmp (A.y a) = 0) :
    let D := nativeCalibrationDifference A p a n iso reg
    (∀ i, D.weight i = 0) ∧ (∑ i, |D.weight i| * covarianceScale (D.dir i) ^ 2) = 0 := by
  dsimp only
  rw [nativeCalibrationDifference, dite_eq_left hBlank]
  exact ⟨fun i => Fin.elim0 i, Fin.sum_univ_zero _⟩

/-- A uniform order-six bound on the two actual inverse prior quadratures
controls the weighted cost of the native difference across the compact date set.
The ordinary inverse bound comes from the registered continuation. -/
theorem nativeCalibration_covarianceBudget_uniform
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ)
    (iso : ∀ a ∈ K, normAmp (A.y a) = 0 →
      ∀ f, Amplitude f → normAmp ((A.tangent a prior.date).direct f) = normAmp f)
    (reg : ∀ a ∈ K, normAmp (A.y a) ≠ 0 → ∀ i : Fin (prior.count n),
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))))
    {U : ℝ} (hU : 0 ≤ U)
    (hOrderSix : ∀ a ∈ K, normAmp (A.y a) ≠ 0 → ∀ i : Fin (prior.count n),
      xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ≤ U ∧
      xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))) ≤ U) :
    ∃ L > (0 : ℝ), ∀ a (ha : a ∈ K),
      let D := nativeCalibrationDifference A prior a n (iso a ha) (reg a ha)
      (∑ i, |D.weight i| * covarianceScale (D.dir i) ^ 2) ≤
        (prior.count n : ℝ) * (1 + (2 + (prior.count n : ℝ) * L ^ 2) * U) ^ 2 := by
  obtain ⟨L, hL, hInverse⟩ := continuation_prior_inverse_norm A hK
  let E := (2 + (prior.count n : ℝ) * L ^ 2) * U
  refine ⟨L, hL, fun a ha => ?_⟩
  dsimp only
  by_cases hBlank : normAmp (A.y a) = 0
  · rw [(nativeCalibration_blank_covariance A prior a n (iso a ha) (reg a ha) hBlank).2]
    positivity
  · rw [nativeCalibrationDifference, dite_eq_right hBlank]
    let D := covarianceDifference prior n (A.tangent a prior.date) (reg a ha hBlank)
    have hDirection (i : Fin D.size) : xNorm 6 (toEnergy units (D.dir i)) ≤ E :=
      covarianceDifference_directionBound prior n 6 (A.tangent a prior.date) (reg a ha hBlank)
        (fun j => hInverse a ha j) (hOrderSix a ha hBlank) i
    change (∑ i, |D.weight i| * covarianceScale (D.dir i) ^ 2) ≤
      (prior.count n : ℝ) * (1 + E) ^ 2
    calc
      _ ≤ ∑ i, |D.weight i| * (1 + E) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact pow_le_pow_left₀ (covarianceScale_pos _).le
          (add_le_add_right (hDirection i) 1) 2
      _ = _ := by
        rw [← Finset.sum_mul]
        exact congrArg (· * (1 + E) ^ 2)
          (covarianceDifference_totalWeight prior n (A.tangent a prior.date) (reg a ha hBlank))

end QG.Scalar.Integration
