import QG.Approximation.Symbols.CompactIntegral

/-! Normalized moments. A relative error with a common positive mass is preserved uniformly, even as the mass of a selected patch tends to zero. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {X Y K I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [TopologicalSpace Y] (μ : Measure K) [IsFiniteMeasure μ]

omit [T2Space K] in
theorem weight_bound (f : K → ℂ) (hf : Continuous f) (d : C(K,ℝ)) {r δ : ℝ}
    (hd : 0 < ∫ k, d k ∂μ)
    (h : ∀ k, ‖f k - ↑(d k * r)‖ ≤ δ * d k) :
    ‖(∫ k, d k ∂μ)⁻¹ * (∫ k, f k ∂μ).re - r‖ ≤ δ := by
  have hi := compact_integrable μ d.continuous
  have hp := norm_integral_le_of_norm_le (f := fun k => f k - ↑(d k * r))
    (hi.const_mul δ) (.of_forall h)
  have hi' : Integrable (fun k => (↑(d k * r) : ℂ)) μ := (hi.mul_const r).ofReal
  rw [integral_sub (compact_integrable _ hf) hi',
    integral_complex_ofReal,integral_mul_const,integral_const_mul] at hp
  have hb := (Complex.abs_re_le_norm _).trans hp
  rw [Complex.sub_re,Complex.ofReal_re] at hb
  rw [Real.norm_eq_abs,← inv_mul_cancel_left₀ hd.ne' r,← mul_sub,abs_mul,abs_inv,abs_of_pos hd,
    inv_mul_le_iff₀ hd,mul_comm _ δ]
  exact hb

theorem normalized_moments [Fintype I] (u : C(K,Y)) (f : I → C(X × K,ℂ))
    (z : C(Y,ℝ)) (d : C(K,ℝ)) (p : I → C(X,ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : 0 < ∫ k, d k ∂μ)
    (h : ∀ i x k, ‖(z (u k) : ℂ) * f i (x,k) - ↑(d k * p i x)‖ ≤ δ * d k) :
    dist ((∫ k, d k ∂μ)⁻¹ • moments μ u f z) p ≤ δ := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hδ).mpr fun i => (ContinuousMap.norm_le _ hδ).mpr fun x => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,moments_apply]
  exact weight_bound μ _ (by fun_prop) d hd (h i x)

end QG.Approximation
