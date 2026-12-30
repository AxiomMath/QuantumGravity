import QG.Scalar.Geometry.CalibrationNative.NativeGaussianComparison

/-! Differentiation of the middle Gaussian convolution in the mesh
coefficient variables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ContDiff
namespace QG.Scalar.Geometry.NativeGaussianJets
open NativeGaussianComparison

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ]

omit [CompleteSpace V] in
theorem average_hasFDerivAt {B : E → V} (hB : ContDiff ℝ 1 B) {M₀ M₁ : ℝ}
    (h₀ : ∀ x, ‖B x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ B x‖ ≤ M₁)
    (ε : ℝ) (x : E) :
    HasFDerivAt (average μ ε B) (average μ ε (fderiv ℝ B) x) x := by
  let F (x ξ : E) := B (x + ε • ξ)
  let G (x ξ : E) := fderiv ℝ B (x + ε • ξ)
  have hBc := hB.continuous
  have hFc (x : E) : Continuous (F x) := by unfold F; fun_prop
  have hGc : Continuous (G x) := (hB.continuous_fderiv (by simp)).comp (by fun_prop)
  have hFi : Integrable (F x) μ := (integrable_const M₀).mono' (hFc x).aestronglyMeasurable
    (Eventually.of_forall fun ξ => h₀ _)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => M₁)
    univ_mem (Eventually.of_forall fun x => (hFc x).aestronglyMeasurable) hFi hGc.aestronglyMeasurable
  · exact Eventually.of_forall fun ξ x _ => h₁ _
  · exact integrable_const _
  · exact Eventually.of_forall fun ξ x _ => by
      simpa only [F, G, Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using ((hB.differentiable one_ne_zero (x + ε • ξ)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (ε • ξ)))

omit [CompleteSpace V] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
private theorem corrected_fderiv {B C : E → V} (hB : Differentiable ℝ B) (hC : Differentiable ℝ C)
    (ε : ℝ) :
    fderiv ℝ (fun x => B x - ε ^ 2 • C x) = fun x =>
      fderiv ℝ B x - ε ^ 2 • fderiv ℝ C x :=
  funext fun x => ((hB x).hasFDerivAt.sub ((hC x).hasFDerivAt.const_smul (ε ^ 2))).fderiv

variable [CompleteSpace E]

/-- The first coefficient derivative of the exact corrected convolution
has the same quadratic scaling as the values. -/
theorem heatCorrected_average_fderiv_le (B C : E → V) {L : ℝ≥0} {B₀ B₁ C₀ C₁ : ℝ}
    (hB : ContDiff ℝ 2 B) (hC : ContDiff ℝ 1 C)
    (hB₀ : ∀ x, ‖B x‖ ≤ B₀) (hB₁ : ∀ x, ‖fderiv ℝ B x‖ ≤ B₁)
    (hC₀ : ∀ x, ‖C x‖ ≤ C₀) (hC₁ : ∀ x, ‖fderiv ℝ C x‖ ≤ C₁)
    (hLip : LipschitzWith L (fderiv ℝ (fderiv ℝ B)))
    (h₁ : Integrable (fun ξ : E => ‖ξ‖) μ)
    (h₂ : Integrable (fun ξ : E => ‖ξ‖ ^ 2) μ)
    (hZero : ∫ ξ : E, ξ ∂μ = 0) (ε : ℝ) (x : E) :
    ‖fderiv ℝ (average μ ε (fun z => B z - ε ^ 2 • C z)) x - fderiv ℝ B x‖ ≤
      ε ^ 2 * ((L : ℝ) * (∫ ξ : E, ‖ξ‖ ^ 2 ∂μ) + C₁) := by
  have hB' : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  have hDiff := corrected_fderiv (hB'.differentiable one_ne_zero) (hC.differentiable one_ne_zero) ε
  have hf₀ (p : E) : ‖B p - ε ^ 2 • C p‖ ≤ B₀ + ε ^ 2 * C₀ := by
    refine (norm_sub_le _ _).trans (add_le_add (hB₀ p) ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hC₀ p) (sq_nonneg ε)
  have hf₁ (p : E) : ‖fderiv ℝ (fun z => B z - ε ^ 2 • C z) p‖ ≤ B₁ + ε ^ 2 * C₁ := by
    rw [hDiff]
    refine (norm_sub_le _ _).trans (add_le_add (hB₁ p) ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hC₁ p) (sq_nonneg ε)
  have hBC : ContDiff ℝ 1 (fun z => B z - ε ^ 2 • C z) := hB'.sub ((contDiff_const (c := ε ^ 2)).smul hC)
  rw [(average_hasFDerivAt (μ := μ) hBC hf₀ hf₁ ε x).fderiv, hDiff]
  exact heatCorrected_average_le (fderiv ℝ B) (fderiv ℝ C)
    ((hB.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable one_ne_zero)
    hLip (hC.continuous_fderiv (by simp)) hC₁ h₁ h₂ hZero ε x

end QG.Scalar.Geometry.NativeGaussianJets
