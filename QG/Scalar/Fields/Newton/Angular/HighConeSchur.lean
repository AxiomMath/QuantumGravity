import QG.ScalarModel.Observables

/-! The Lebesgue L² bound for the majorant of the cone commutator. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

private theorem high_cone_weighted_cs {A B : Space3 → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hA₀ : ∀ k, 0 ≤ A k)
    (hB₀ : ∀ k, 0 ≤ B k) (hAi : Integrable A volume)
    (hABi : Integrable (fun k => A k * B k ^ 2) volume) :
    (∫ k, A k * B k) ^ 2 ≤ (∫ k, A k) * ∫ k, A k * B k ^ 2 := by
  let U (k : Space3) := Real.sqrt (A k)
  let V (k : Space3) := U k * B k
  have hUm : Measurable U := hA.sqrt
  have hU (k : Space3) : U k ^ 2 = A k := Real.sq_sqrt (hA₀ k)
  have hV (k : Space3) : V k ^ 2 = A k * B k ^ 2 := by
    change (U k * B k) ^ 2 = _
    rw [mul_pow, hU]
  have hU2 : MemLp U 2 volume := by
    apply (memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).2
    simpa only [hU] using hAi
  have hV2 : MemLp V 2 volume := by
    apply (memLp_two_iff_integrable_sq (hUm.mul hB).aestronglyMeasurable).2
    change Integrable (fun k => V k ^ 2) volume
    simpa only [hV] using hABi
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := U) (g := V) (ae_of_all _ fun k => Real.sqrt_nonneg (A k))
    (ae_of_all _ fun k => mul_nonneg (Real.sqrt_nonneg (A k)) (hB₀ k))
    (by simpa using hU2) (by simpa using hV2)
  have hUV (k : Space3) : U k * V k = A k * B k := by
    change U k * (U k * B k) = _
    rw [← mul_assoc, ← pow_two, hU]
  simp_rw [hUV, Real.rpow_two, hU, hV, ← Real.sqrt_eq_rpow] at hcs
  refine (pow_le_pow_left₀ (integral_nonneg fun k => mul_nonneg (hA₀ k) (hB₀ k)) hcs 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg hA₀),
    Real.sq_sqrt (integral_nonneg fun k => mul_nonneg (hA₀ k) (sq_nonneg _))]

/-- An almost-everywhere convolution majorant with a nonnegative integrable kernel on
three-dimensional Lebesgue measure gives the squared L² bound with its exact mass. -/
theorem high_cone_schur {F : Space3 → ℝ} {f g : Space3 → ℂ} {K : ℝ}
    (hF : Measurable F) (hFi : Integrable F volume) (hF₀ : ∀ z, 0 ≤ F z)
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hK : 0 ≤ K)
    (h : ∀ᵐ p ∂(volume : Measure Space3), ‖g p‖ ≤ K * ∫ k, F (k - p) * ‖f k‖) :
    (∫ p, ‖g p‖ ^ 2) ≤ (K * (∫ z, F z)) ^ 2 * (∫ k, ‖f k‖ ^ 2) := by
  let D := ∫ z, F z
  let W (q : Space3 × Space3) := F (q.2 - q.1) * ‖f q.2‖ ^ 2
  have hfSq := hf₂.norm.integrable_sq
  have hgSq := hg₂.norm.integrable_sq
  have hWm : Measurable W :=
    (hF.comp (measurable_snd.sub measurable_fst)).mul ((hf.comp measurable_snd).norm.pow_const 2)
  have hW₀ (p k : Space3) : 0 ≤ W (p, k) := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hcol (k : Space3) : (∫ p, W (p, k)) = D * ‖f k‖ ^ 2 := by
    change (∫ p, F (k - p) * ‖f k‖ ^ 2) = _
    rw [integral_mul_const, integral_sub_left_eq_self F volume k]
  have hWi : Integrable W (volume.prod volume) := by
    refine (integrable_prod_iff' hWm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun k => (hFi.comp_sub_left k).mul_const (‖f k‖ ^ 2)
    · have hcolNorm (k : Space3) : (∫ p, ‖W (p, k)‖) = D * ‖f k‖ ^ 2 := by
        simp_rw [Real.norm_of_nonneg (hW₀ _ k), hcol k]
      simpa only [hcolNorm] using hfSq.const_mul D
  have hsq : ∀ᵐ p ∂(volume : Measure Space3),
      ‖g p‖ ^ 2 ≤ (K ^ 2 * D) * ∫ k, W (p, k) := by
    filter_upwards [h, hWi.prod_right_ae] with p hp hrow
    have hcs : (∫ k, F (k - p) * ‖f k‖) ^ 2 ≤
        (∫ k, F (k - p)) * ∫ k, W (p, k) := high_cone_weighted_cs
      (hF.comp (measurable_id.sub measurable_const)) hf.norm
      (fun k => hF₀ (k - p)) (fun k => norm_nonneg (f k)) (hFi.comp_sub_right p) hrow
    rw [integral_sub_right_eq_self F p] at hcs
    calc
      _ ≤ (K * (∫ k, F (k - p) * ‖f k‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
      _ ≤ K ^ 2 * (D * ∫ k, W (p, k)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hcs (pow_nonneg hK 2)
      _ = _ := (mul_assoc _ _ _).symm
  calc
    _ ≤ ∫ p, (K ^ 2 * D) * ∫ k, W (p, k) :=
      integral_mono_ae hgSq (hWi.integral_prod_left.const_mul _) hsq
    _ = _ := by
      rw [integral_const_mul, integral_integral_swap hWi]
      simp_rw [hcol]
      rw [integral_const_mul]
      ring

end QG.Scalar.Fields
