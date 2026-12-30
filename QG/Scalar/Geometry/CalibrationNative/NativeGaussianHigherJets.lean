import QG.Scalar.Geometry.CalibrationNative.NativeGaussianJets

/-! All finite jets of the corrected middle Gaussian comparison. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ContDiff
namespace QG.Scalar.Geometry.NativeGaussianHigherJets
open NativeGaussianComparison NativeGaussianJets

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ]

set_option backward.isDefEq.respectTransparency false in
theorem iteratedFDeriv_average {B : E → V} (hB : ContDiff ℝ ∞ B) {M : ℕ → ℝ}
    (hM : ∀ k x, ‖iteratedFDeriv ℝ k B x‖ ≤ M k) (ε : ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (NativeGaussianComparison.average μ ε B) = NativeGaussianComparison.average μ ε (iteratedFDeriv ℝ k B) := by
  have hb (n : ℕ) : ContDiff ℝ 1 (iteratedFDeriv ℝ n B) :=
    hB.iteratedFDeriv_right (by simp)
  induction k with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def, NativeGaussianComparison.average]
    have hi₀ : Integrable (fun ξ => B (x + ε • ξ)) μ :=
      (integrable_const (μ := μ) (M 0)).mono' (hB.continuous.comp
        (show Continuous (fun ξ : E => x + ε • ξ) by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by simpa using hM 0 (x + ε • ξ))
    exact ((continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi₀).symm
  | succ k ih =>
    funext x
    have hBound (x : E) : ‖fderiv ℝ (iteratedFDeriv ℝ k B) x‖ ≤ M (k + 1) := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hM _ _
    have hD := average_hasFDerivAt (μ := μ) (hb k) (hM k) hBound ε x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, hD.fderiv]
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm
    change e (∫ ξ, fderiv ℝ (iteratedFDeriv ℝ k B) (x + ε • ξ) ∂μ) =
      ∫ ξ, e (fderiv ℝ (iteratedFDeriv ℝ k B) (x + ε • ξ)) ∂μ
    let resultGroup : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) V) :=
      ContinuousMultilinearMap.normedAddCommGroup
    let inputGroup : NormedAddCommGroup (E [×k]→L[ℝ] V) := ContinuousMultilinearMap.normedAddCommGroup'
    let derivativeGroup : NormedAddCommGroup (E →L[ℝ] E [×k]→L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
    let toJet : (E →L[ℝ] E [×k]→L[ℝ] V) ≃ₗᵢ[ℝ] (E [×k + 1]→L[ℝ] V) := e
    exact (@LinearIsometry.integral_comp_comm E (E →L[ℝ] E [×k]→L[ℝ] V)
      (E [×k + 1]→L[ℝ] V) _ μ ℝ _ derivativeGroup _ resultGroup _ _ _ _ _
      toJet.toLinearIsometry (fun ξ => fderiv ℝ (iteratedFDeriv ℝ k B) (x + ε • ξ))).symm

variable [CompleteSpace E]

/-- The exact corrected symbol has a quadratic Gaussian bias at every
finite derivative order, with the global derivative suprema displayed. -/
theorem heatCorrected_average_iteratedFDeriv_le (B C : E → V)
    {M : ℕ → ℝ≥0} {N : ℕ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hM : ∀ k x, ‖iteratedFDeriv ℝ k B x‖ ≤ M k)
    (hN : ∀ k x, ‖iteratedFDeriv ℝ k C x‖ ≤ N k)
    (h₁ : Integrable (fun ξ : E => ‖ξ‖) μ)
    (h₂ : Integrable (fun ξ : E => ‖ξ‖ ^ 2) μ)
    (hZero : ∫ ξ : E, ξ ∂μ = 0) (ε : ℝ) (k : ℕ) (x : E) :
    let Q := NativeGaussianComparison.average μ ε (fun z => B z - ε ^ 2 • C z)
    ContDiff ℝ ∞ Q ∧ ‖iteratedFDeriv ℝ k (fun z => Q z - B z) x‖ ≤
      ε ^ 2 * ((M (k + 2) : ℝ) * (∫ ξ : E, ‖ξ‖ ^ 2 ∂μ) + N k) := by
  let S (z : E) := B z - ε ^ 2 • C z
  have hS : ContDiff ℝ ∞ S := hB.sub (contDiff_const.smul hC)
  have hEq (n : ℕ) : iteratedFDeriv ℝ n S =
      fun z => iteratedFDeriv ℝ n B z - ε ^ 2 • iteratedFDeriv ℝ n C z := by
    funext z
    change iteratedFDeriv ℝ n (B - (fun _ : E => ε ^ 2) • C) z = _
    rw [iteratedFDeriv_sub_apply (hB.contDiffAt.of_le (by simp))
      ((contDiff_const.smul hC).contDiffAt.of_le (by simp))]
    change _ - iteratedFDeriv ℝ n (ε ^ 2 • C) z = _
    rw [iteratedFDeriv_const_smul_apply (hC.contDiffAt.of_le (by simp))]
  have hPrice (n : ℕ) (z : E) : ‖iteratedFDeriv ℝ n S z‖ ≤ M n + ε ^ 2 * N n := by
    rw [hEq]
    refine (norm_sub_le _ _).trans (add_le_add (hM n z) ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hN n z) (sq_nonneg ε)
  have hD : ContDiff ℝ 2 (iteratedFDeriv ℝ k B) := hB.iteratedFDeriv_right (by simp)
  have hLip : LipschitzWith (M (k + 2)) (fderiv ℝ (iteratedFDeriv ℝ k B)) := by
    have hNext : ContDiff ℝ 1 (iteratedFDeriv ℝ (k + 1) B) := hB.iteratedFDeriv_right (by simp)
    have hNextLip : LipschitzWith (M (k + 2)) (iteratedFDeriv ℝ (k + 1) B) :=
      lipschitzWith_of_nnnorm_fderiv_le (hNext.differentiable one_ne_zero) fun z => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, norm_fderiv_iteratedFDeriv]
        exact hM (k + 2) z
    rw [fderiv_iteratedFDeriv (n := k)]
    simpa only [one_mul] using
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).isometry.lipschitzWith.comp hNextLip
  have hSmooth : ContDiff ℝ ∞ (NativeGaussianComparison.average μ ε S) := by
    apply contDiff_of_differentiable_iteratedFDeriv
    intro n _
    rw [iteratedFDeriv_average hS hPrice ε n]
    intro z
    have hDn : ContDiff ℝ 1 (iteratedFDeriv ℝ n S) := hS.iteratedFDeriv_right (by simp)
    have hBound (y : E) : ‖fderiv ℝ (iteratedFDeriv ℝ n S) y‖ ≤ M (n + 1) + ε ^ 2 * N (n + 1) := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hPrice _ _
    exact (average_hasFDerivAt hDn (hPrice n) hBound ε z).differentiableAt
  refine ⟨hSmooth, ?_⟩
  change ‖iteratedFDeriv ℝ k (NativeGaussianComparison.average μ ε S - B) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hSmooth.contDiffAt.of_le (by simp)) (hB.contDiffAt.of_le (by simp)),
    iteratedFDeriv_average (μ := μ) hS hPrice ε k, hEq]
  exact heatCorrected_average_le (iteratedFDeriv ℝ k B) (iteratedFDeriv ℝ k C)
    (hD.differentiable (by norm_num)) hLip
    (hC.continuous_iteratedFDeriv (by simp)) (hN k) h₁ h₂ hZero ε x

end QG.Scalar.Geometry.NativeGaussianHigherJets
