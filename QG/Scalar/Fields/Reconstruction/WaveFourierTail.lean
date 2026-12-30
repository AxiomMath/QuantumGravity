import QG.Scalar.Fields.Reconstruction.WaveFourierCut
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong approximation and the Fourier tail cost in the ordinary wave norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

theorem waveL2_norm_sq (v : WaveFourierL2) :
    ‖v‖ ^ 2 = ∫ k, ‖v k‖ ^ 2 := by
  have h := Complex.reCLM.integral_comp_comm (L2.integrable_inner v v)
  change (∫ k, (⟪v k,v k⟫_ℂ).re) = (∫ k, ⟪v k,v k⟫_ℂ).re at h
  rw [← L2.inner_def, inner_self_eq_norm_sq_to_K] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  simpa [pow_two, Complex.mul_re] using h.symm

theorem spatialWaveCutoff_sub_fourier_ae (n : ℕ) (v : WaveFourierL2) :
    ⇑(F (v - spatialWaveCutoff n v)) =ᵐ[volume]
      (Metric.ball (0 : Space3) (n : ℝ))ᶜ.indicator (⇑(F v)) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (F v) (F (spatialWaveCutoff n v)),
    spatialWaveCutoff_fourier_ae n v] with k h₁ h₂
  change _ = F v k - F (spatialWaveCutoff n v) k at h₁
  change F (spatialWaveCutoff n v) k = _ at h₂
  rw [h₁, h₂]
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;> simp [hk]

/-- A bound on the uncut Fourier moment controls the discarded physical
L² norm with the inverse power of the cutting radius. -/
theorem spatialWaveCutoff_tail_bound {n : ℕ} (hn : 0 < n) (m : ℕ)
    (v w : WaveFourierL2)
    (hw : ∀ᵐ k ∂volume, ‖k‖ ^ m * ‖(F v) k‖ ≤ ‖(F w) k‖) :
    ‖v - spatialWaveCutoff n v‖ ≤ ((n : ℝ) ^ m)⁻¹ * ‖w‖ := by
  rw [← F.norm_map (v - spatialWaveCutoff n v), ← F.norm_map w]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [spatialWaveCutoff_sub_fourier_ae n v, hw] with k hk hkw
  rw [hk]
  classical
  by_cases hb : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · rw [indicator_of_notMem (show k ∉ (Metric.ball (0 : Space3) (n : ℝ))ᶜ from fun h => h hb), norm_zero]
    positivity
  · rw [indicator_of_mem (show k ∈ (Metric.ball (0 : Space3) (n : ℝ))ᶜ from hb)]
    have hnk : (n : ℝ) ≤ ‖k‖ := le_of_not_gt (fun h => hb (mem_ball_zero_iff.mpr h))
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ m), mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnk m) (norm_nonneg _)).trans hkw

/-- The sharp Fourier ball projections converge strongly to the identity
on all spatial L² states. -/
theorem spatialWaveCutoff_tendsto (v : WaveFourierL2) :
    Tendsto (fun n => spatialWaveCutoff n v) atTop (𝓝 v) := by
  classical
  let f := (F v : WaveFourierL2)
  let B (n : ℕ) := Metric.ball (0 : Space3) (n : ℝ)
  let g (n : ℕ) (k : Space3) := (B n)ᶜ.indicator (fun x => ‖f x‖ ^ 2) k
  have hf : Integrable (fun k => ‖f k‖ ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f).norm).mp (Lp.memLp f).norm
  have hg : Tendsto (fun n => ∫ k, g n k) atTop (𝓝 (0 : ℝ)) := by
    rw [← show (∫ (_ : Space3), (0 : ℝ)) = 0 from integral_zero _ _]
    refine tendsto_integral_of_dominated_convergence (fun k => ‖f k‖ ^ 2)
      (fun n => hf.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl)
      hf (fun n => Eventually.of_forall fun k => ?_) ?_
    · by_cases hk : k ∈ B n <;> simp [g,hk]
    · refine Eventually.of_forall fun k => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖k‖)] with n hn
      have hk : k ∈ B n := mem_ball_zero_iff.mpr hn
      simp [g,hk]
  have he (n : ℕ) : ‖v - spatialWaveCutoff n v‖ ^ 2 = ∫ k, g n k := by
    rw [← F.norm_map (v - spatialWaveCutoff n v), waveL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [spatialWaveCutoff_sub_fourier_ae n v] with k hk
    rw [hk]
    by_cases h : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;> simp [g, B, f, h]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.tendsto 0).comp hg
  simpa [← he, Real.sqrt_sq (norm_nonneg _), norm_sub_rev, Function.comp_def] using h

end QG.Scalar.Fields
