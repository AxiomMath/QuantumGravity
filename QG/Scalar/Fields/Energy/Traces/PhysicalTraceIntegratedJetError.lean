import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearCorrection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Integration of the value and full derivative of the complementary-mesh error. -/

noncomputable section
open Filter MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

private def correctionJetError (U : E → ℝ) (P H : E →L[ℝ] E) (z : E) : ℝ :=
  regularEnergyCorrectionLocalJet U P H z - U (H z)

private def correctionJetDerivative (U : E → ℝ) (P H : E →L[ℝ] E) (z : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ U (P z)).comp H +
    ((fderiv ℝ (fderiv ℝ U) (P z)).comp P).flip ((H - P) z) - (fderiv ℝ U (H z)).comp H

private theorem correctionJetDerivative_hasFDerivAt (U : E → ℝ) (hU : ContDiff ℝ 2 U)
    (P H : E →L[ℝ] E) (z : E) :
    HasFDerivAt (correctionJetError U P H) (correctionJetDerivative U P H z) z :=
  (regularEnergyCorrectionLocalJet_hasFDerivAt U P H z hU.contDiffAt).sub
    (((hU.differentiable (by decide) (H z)).hasFDerivAt).comp z H.hasFDerivAt)

private theorem correctionJetError_le (U : E → ℝ) (hU : ContDiff ℝ 2 U)
    (P H : E →L[ℝ] E) (z : E) {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ w, ‖fderiv ℝ U w‖ ≤ C₁) (h₂ : ∀ w, ‖fderiv ℝ (fderiv ℝ U) w‖ ≤ C₂) :
    ‖correctionJetError U P H z‖ ≤ 2 * C₁ * ‖(H - P) z‖ ∧
    ‖correctionJetDerivative U P H z‖ ≤ C₂ * (‖H‖ + ‖P‖) * ‖(H - P) z‖ := by
  have h := regularEnergyCorrectionLocalJet_error U P H z (convex_univ (𝕜 := ℝ) (E := E))
    (mem_univ _) (mem_univ _) (fun _ _ => hU.contDiffAt) hC₂ (fun w _ => h₁ w) (fun w _ => h₂ w)
  have hd := h.2
  rw [(regularEnergyCorrectionLocalJet_hasFDerivAt U P H z hU.contDiffAt).fderiv,
    (((hU.differentiable (by decide) (H z)).hasFDerivAt).comp z H.hasFDerivAt).fderiv] at hd
  exact ⟨h.1, hd⟩

/-- Integrate on the actual active translation strip, with the exterior weight and its
full derivative. Smallness of the complementary map is used at the evaluation point. -/
theorem physicalTrace_integrated_correction_error (U : E → ℝ) (hU : ContDiff ℝ 2 U)
    (P H : Y → E →L[ℝ] E) (hcP : Continuous P) (hcH : Continuous H)
    (A : E → Y → ℝ) (A' : E → Y → E →L[ℝ] ℝ)
    (hcA : ∀ w, Continuous (A w)) (hcA' : ∀ w, Continuous (A' w))
    (hA : ∀ y w, HasFDerivAt (fun v => A v y) (A' w y) w)
    (z : E) {ρ L C₁ C₂ B₀ B₁ ε : ℝ} (hρ : 0 < ρ)
    (hL : 0 ≤ L) (hmap : ∀ y, ‖H y‖ + ‖P y‖ ≤ L)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ w, ‖fderiv ℝ U w‖ ≤ C₁) (h₂ : ∀ w, ‖fderiv ℝ (fderiv ℝ U) w‖ ≤ C₂)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hExterior₀ : ∀ w ∈ ball z ρ, ∀ y, ‖A w y‖ ≤ B₀)
    (hExterior₁ : ∀ w ∈ ball z ρ, ∀ y, ‖A' w y‖ ≤ B₁)
    (hTail : ∀ᵐ y ∂μ, ‖(H y - P y) z‖ ≤ ε) :
    let D (w : E) := ∫ y, A w y * (regularEnergyCorrectionLocalJet U (P y) (H y) w - U (H y w)) ∂μ
    DifferentiableAt ℝ D z ∧
      ‖D z‖ ≤ (μ univ).toReal * (B₀ * (2 * C₁) * ε) ∧
      ‖fderiv ℝ D z‖ ≤ (μ univ).toReal * ((2 * C₁ * B₁ + B₀ * (C₂ * L)) * ε) := by
  intro D
  let F (w : E) (y : Y) := A w y * correctionJetError U (P y) (H y) w
  let F' (w : E) (y : Y) := correctionJetError U (P y) (H y) w • A' w y +
    A w y • correctionJetDerivative U (P y) (H y) w
  let K := 2 * C₁ * B₁ + B₀ * (C₂ * L)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD (w : E) (y : Y) : HasFDerivAt (F · y) (F' w y) w := by
    simpa only [F, F', add_comm] using (hA y w).fun_mul
      (correctionJetDerivative_hasFDerivAt U hU (P y) (H y) w)
  have hcE (w : E) : Continuous (fun y => correctionJetError U (P y) (H y) w) := by
    unfold correctionJetError regularEnergyCorrectionLocalJet
    have h₁c := hU.continuous_fderiv (by decide)
    have hP := hcP.clm_apply (continuous_const (y := w))
    have hH := hcH.clm_apply (continuous_const (y := w))
    have hsub := (hcH.sub hcP).clm_apply (continuous_const (y := w))
    exact ((hU.continuous.comp hP).add ((h₁c.comp hP).clm_apply hsub)).sub (hU.continuous.comp hH)
  have hcF (w : E) : AEStronglyMeasurable (F w) μ :=
    ((hcA w).mul (hcE w)).comp_aestronglyMeasurable aestronglyMeasurable_id
  have hcD (w : E) : Continuous (fun y => correctionJetDerivative U (P y) (H y) w) := by
    unfold correctionJetDerivative
    have h₁c := hU.continuous_fderiv (by decide)
    have h₂c := (hU.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)
    have hP := hcP.clm_apply (continuous_const (y := w))
    have hH := hcH.clm_apply (continuous_const (y := w))
    have hsub := (hcH.sub hcP).clm_apply (continuous_const (y := w))
    have hFlip : Continuous (fun y => ((fderiv ℝ (fderiv ℝ U) (P y w)).comp (P y)).flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp ((h₂c.comp hP).clm_comp hcP)
    exact (((h₁c.comp hP).clm_comp hcH).add (hFlip.clm_apply hsub)).sub ((h₁c.comp hH).clm_comp hcH)
  have hcF' : AEStronglyMeasurable (F' z) μ :=
    (((hcE z).smul (hcA' z)).add ((hcA z).smul (hcD z))).comp_aestronglyMeasurable
      aestronglyMeasurable_id
  have hf_le (w : E) (hw : w ∈ ball z ρ) (y : Y) :
      ‖F w y‖ ≤ (B₀ * (2 * C₁)) * ‖(H y - P y) w‖ := by
    change ‖A w y * correctionJetError U (P y) (H y) w‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hExterior₀ w hw y) (correctionJetError_le U hU (P y) (H y) w hC₂ h₁ h₂).1
      (norm_nonneg _) hB₀
  have hf'_le (w : E) (hw : w ∈ ball z ρ) (y : Y) :
      ‖F' w y‖ ≤ K * ‖(H y - P y) w‖ := by
    obtain ⟨he, hde⟩ := correctionJetError_le U hU (P y) (H y) w hC₂ h₁ h₂
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul]
    calc
      _ ≤ (2 * C₁ * ‖(H y - P y) w‖) * B₁ + B₀ * (C₂ * L * ‖(H y - P y) w‖) := by
        refine add_le_add (mul_le_mul he (hExterior₁ w hw y) (norm_nonneg _) (by positivity)) ?_
        exact mul_le_mul (hExterior₀ w hw y)
          (hde.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmap y) hC₂) (norm_nonneg _)))
          (norm_nonneg _) hB₀
      _ = _ := by dsimp only [K]; ring
  have hValue : ∀ᵐ y ∂μ, ‖F z y‖ ≤ B₀ * (2 * C₁) * ε :=
    hTail.mono fun y hy => (hf_le z (mem_ball_self hρ) y).trans
      (mul_le_mul_of_nonneg_left hy (by positivity))
  have hG : ∀ᵐ y ∂μ, ‖F' z y‖ ≤ K * ε :=
    hTail.mono fun y hy => (hf'_le z (mem_ball_self hρ) y).trans (mul_le_mul_of_nonneg_left hy hK)
  have hInt : Integrable (F z) μ := (integrable_const (B₀ * (2 * C₁) * ε)).mono' (hcF z)
    hValue
  have hNear (w : E) (hw : w ∈ ball z ρ) (y : Y) : ‖F' w y‖ ≤ K * (L * (‖z‖ + ρ)) := by
    have hw' : ‖w‖ ≤ ‖z‖ + ρ := by
      have hdist : ‖w - z‖ < ρ := by simpa only [mem_ball, dist_eq_norm] using hw
      have ht := norm_add_le (w - z) z
      rw [sub_add_cancel] at ht
      linarith
    have hy : ‖H y - P y‖ ≤ L := (norm_sub_le _ _).trans (hmap y)
    exact (hf'_le w hw y).trans (mul_le_mul_of_nonneg_left
      (((H y - P y).le_opNorm w).trans (mul_le_mul hy hw' (norm_nonneg _) hL)) hK)
  have hDiff : HasFDerivAt D (∫ y, F' z y ∂μ) z :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z hρ)
      (Eventually.of_forall hcF) hInt hcF'
      (ae_of_all _ fun y w hw => hNear w hw y) (integrable_const (K * (L * (‖z‖ + ρ))))
      (ae_of_all _ fun y w _ => hD w y)
  refine ⟨hDiff.differentiableAt, ?_, ?_⟩
  · change ‖∫ y, F z y ∂μ‖ ≤ _
    exact (norm_integral_le_of_norm_le (integrable_const _) hValue).trans_eq
      (by simp [integral_const, smul_eq_mul, Measure.real])
  · rw [hDiff.fderiv]
    exact (norm_integral_le_of_norm_le (integrable_const _) hG).trans_eq
      (by simp [integral_const, smul_eq_mul, Measure.real, K])

end QG.Scalar.Fields
