import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! A centred Gaussian smoothing estimate for the middle anti-Wick
symbol. The estimate preserves the prescribed heat term. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace QG.Scalar.Geometry.NativeGaussianComparison

section CenteredComparison

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

def average (μ : Measure E) (ε : ℝ) (B : E → V) (x : E) : V :=
  ∫ ξ, B (x + ε • ξ) ∂μ

omit [CompleteSpace V] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem firstOrderRemainder_le {B : E → V} {L : ℝ≥0}
    (hB : Differentiable ℝ B) (hLip : LipschitzWith L (fderiv ℝ B)) (x u : E) :
    ‖B (x + u) - B x - fderiv ℝ B x u‖ ≤ (L : ℝ) * ‖u‖ ^ 2 := by
  let g (t : ℝ) := B (x + t • u) - t • fderiv ℝ B x u
  have hArg (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • u) u t :=
    by simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have hg (t : ℝ) : HasDerivAt g ((fderiv ℝ B (x + t • u) - fderiv ℝ B x) u) t :=
    (((hB (x + t • u)).hasFDerivAt.comp_hasDerivAt t (hArg t)).sub
      ((hasDerivAt_id t).smul_const (fderiv ℝ B x u))).congr_deriv (by simp)
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(fderiv ℝ B (x + t • u) - fderiv ℝ B x) u‖ ≤ (L : ℝ) * ‖u‖ ^ 2 := by
    have hLip' := hLip.norm_sub_le (x + t • u) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hLip'
    calc
      _ ≤ ‖fderiv ℝ B (x + t • u) - fderiv ℝ B x‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((L : ℝ) * (t * ‖u‖)) * ‖u‖ := mul_le_mul_of_nonneg_right hLip' (norm_nonneg _)
      _ ≤ _ := by
        calc
          _ = (L : ℝ) * ‖u‖ ^ 2 * t := by ring
          _ ≤ (L : ℝ) * ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left ht.2.le (by positivity)
          _ = _ := mul_one _
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt) hbound
  simpa only [g, zero_smul, one_smul, add_zero, sub_zero, sub_right_comm] using h

/-- For a mean-zero law with finite second norm moment the exact
heat-corrected average differs from the original value by the expected
quadratic cost. In the native application `C` is the one-contraction
symbol and `ε = r⁻¹`. -/
theorem heatCorrected_average_le (B C : E → V) {L : ℝ≥0} {M : ℝ}
    (hB : Differentiable ℝ B) (hLip : LipschitzWith L (fderiv ℝ B))
    (hC : Continuous C) (hM : ∀ x, ‖C x‖ ≤ M)
    (h₁ : Integrable (fun ξ : E => ‖ξ‖) μ)
    (h₂ : Integrable (fun ξ : E => ‖ξ‖ ^ 2) μ)
    (hZero : ∫ ξ : E, ξ ∂μ = 0) (ε : ℝ) (x : E) :
    ‖average μ ε (fun z => B z - ε ^ 2 • C z) x - B x‖ ≤
      ε ^ 2 * ((L : ℝ) * (∫ ξ : E, ‖ξ‖ ^ 2 ∂μ) + M) := by
  let R (ξ : E) := B (x + ε • ξ) - B x - fderiv ℝ B x (ε • ξ)
  let G (ξ : E) := fderiv ℝ B x (ε • ξ)
  let Ct (ξ : E) := C (x + ε • ξ)
  have hRc : Continuous R := by
    dsimp [R]
    have hBc := hB.continuous
    fun_prop
  have hRt (ξ : E) : ‖R ξ‖ ≤ (L : ℝ) * ε ^ 2 * ‖ξ‖ ^ 2 := by
    simpa [R, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc] using
      firstOrderRemainder_le hB hLip x (ε • ξ)
  have hRi : Integrable R μ := ((h₂.const_mul ((L : ℝ) * ε ^ 2))).mono' hRc.aestronglyMeasurable
    (Eventually.of_forall hRt)
  have hGi : Integrable G μ := by
    have hGc : Continuous G := by dsimp [G]; fun_prop
    apply (h₁.const_mul (‖fderiv ℝ B x‖ * ‖ε‖)).mono' hGc.aestronglyMeasurable
    exact Eventually.of_forall fun ξ => by
      simpa [G, norm_smul, mul_assoc] using (fderiv ℝ B x).le_opNorm (ε • ξ)
  have hCi : Integrable Ct μ := by
    have hc : Continuous Ct := by dsimp [Ct]; fun_prop
    apply (integrable_const M).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun ξ => hM _
  have hGz : (∫ ξ, G ξ ∂μ) = 0 := by
    have hi : Integrable (fun ξ : E => ξ) μ := (integrable_norm_iff continuous_id.aestronglyMeasurable).mp h₁
    calc
      _ = fderiv ℝ B x (∫ ξ : E, ε • ξ ∂μ) := (fderiv ℝ B x).integral_comp_comm (hi.smul ε)
      _ = 0 := by rw [integral_smul, hZero, smul_zero, map_zero]
  have hSplit (ξ : E) : B (x + ε • ξ) - ε ^ 2 • C (x + ε • ξ) =
      (R ξ + G ξ + B x) - ε ^ 2 • Ct ξ := by simp [R, G, Ct]
  simp only [average, hSplit]
  have hInt : (∫ ξ : E, R ξ + G ξ + B x - ε ^ 2 • Ct ξ ∂μ) - B x =
      (∫ ξ, R ξ ∂μ) - ε ^ 2 • (∫ ξ, Ct ξ ∂μ) := by
    let H : E → V := (R + G) + (fun _ => B x)
    have hiH : Integrable H μ := (hRi.add hGi).add (integrable_const _)
    change (∫ ξ, H ξ - (ε ^ 2 • Ct) ξ ∂μ) - _ = _
    rw [integral_sub hiH (hCi.smul _)]
    change (∫ ξ, (R + G) ξ + B x ∂μ) - (∫ ξ, (ε ^ 2 • Ct) ξ ∂μ) - _ = _
    rw [integral_add (hRi.add hGi) (integrable_const _)]
    simp only [Pi.add_apply]
    rw [integral_add hRi hGi, hGz, add_zero, integral_const, probReal_univ, one_smul]
    have hCInt : (∫ ξ, (ε ^ 2 • Ct) ξ ∂μ) = ε ^ 2 • (∫ ξ, Ct ξ ∂μ) := integral_smul _ _
    rw [hCInt]
    abel
  rw [hInt]
  have hRNorm : ‖∫ ξ, R ξ ∂μ‖ ≤ (L : ℝ) * ε ^ 2 * (∫ ξ : E, ‖ξ‖ ^ 2 ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    exact (integral_mono_ae hRi.norm (h₂.const_mul _) (Eventually.of_forall hRt)).trans_eq
      (integral_const_mul _ _)
  have hCNorm : ‖∫ ξ, Ct ξ ∂μ‖ ≤ M := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := Ct) (Eventually.of_forall fun ξ => hM (x + ε • ξ))
  calc
    _ ≤ ‖∫ ξ, R ξ ∂μ‖ + ‖ε ^ 2 • ∫ ξ, Ct ξ ∂μ‖ := norm_sub_le _ _
    _ ≤ (L : ℝ) * ε ^ 2 * (∫ ξ : E, ‖ξ‖ ^ 2 ∂μ) + ε ^ 2 * M := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
      exact add_le_add hRNorm (mul_le_mul_of_nonneg_left hCNorm (sq_nonneg ε))
    _ = _ := by ring

end CenteredComparison

end QG.Scalar.Geometry.NativeGaussianComparison
