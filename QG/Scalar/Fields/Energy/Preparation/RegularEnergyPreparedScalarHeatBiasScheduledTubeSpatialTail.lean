import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeReadRadius
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Localization in the original spatial Lebesgue measure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

private theorem scheduledTube_fourier_localize (M f : Space3 → ℂ) (hM : Integrable M)
    (hf : Integrable f) (a : ℝ) (y : Space3) :
    𝓕 (fun k => M k * 𝓕 f (a • k)) y = ∫ x, f x * 𝓕 M (y + a • x) := by
  let L : Space3 →ₗ[ℝ] Space3 →ₗ[ℝ] ℝ := a • innerₗ Space3
  let M_y (k : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪k, y⟫_ℝ) * Complex.I) * M k
  have hL (x k : Space3) : L x k = ⟪x, a • k⟫_ℝ := by
    simp [L, real_inner_smul_right]
  have hFlip : L.flip = L := by
    ext x k
    simp only [LinearMap.flip_apply, hL, real_inner_smul_right, real_inner_comm k x]
  have hTransform (u : Space3 → ℂ) (k : Space3) :
      VectorFourier.fourierIntegral Real.fourierChar volume L u k = 𝓕 u (a • k) := by
    rw [Real.fourier_eq, VectorFourier.fourierIntegral]
    simp only [hL]
  have hMod : Integrable M_y := by
    refine hM.norm.mono' ((by fun_prop : Continuous (fun k : Space3 =>
      Complex.exp (↑(-2 * Real.pi * ⟪k, y⟫_ℝ) * Complex.I))).aestronglyMeasurable.mul
      hM.aestronglyMeasurable) (.of_forall fun k => ?_)
    simp only [M_y, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_rfl
  have hPhase (u : Space3) : 𝓕 M_y u = 𝓕 M (y + u) := by
    rw [Real.fourier_eq', Real.fourier_eq']
    apply integral_congr_ae
    exact .of_forall fun k => by
      simp only [M_y, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add, inner_add_right]
      congr 3
      push_cast
      ring
  have h : Continuous (fun q : Space3 × Space3 => L q.1 q.2) := by
    simp only [hL, real_inner_smul_right]
    exact continuous_const.mul (innerSL ℝ (E := Space3)).continuous₂
  have hSwap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := L) Real.continuous_fourierChar h hf hMod
  rw [hFlip] at hSwap
  simp_rw [hTransform, hPhase, smul_eq_mul] at hSwap
  rw [← hSwap, Real.fourier_eq']
  apply integral_congr_ae
  exact .of_forall fun k => by simp only [smul_eq_mul, M_y]; ring

/-- A Schwartz multiplier on an ordinary physical profile gives a
pointwise spatial tail. The constant is uniform for dilations in the
given positive interval and depends on one weighted Lebesgue integral
of the multiplier's Schwartz kernel. -/
theorem regularHeatScheduledTube_localized_fourier_tail
    (M : 𝓢(Space3, ℂ)) {f : Space3 → ℂ} (hf : Integrable f)
    {B a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (hB : 0 ≤ B)
    (hDecay : ∀ x, (1 + ‖x‖) ^ 2 * ‖f x‖ ≤ B)
    {a : ℝ} (ha : a ∈ Icc a₀ a₁) (y : Space3) :
    (1 + ‖y‖) ^ 2 * ‖𝓕 (fun k => M k * 𝓕 f (a • k)) y‖ ≤
      ((a₀ ^ 3)⁻¹ * (max 1 a₁) ^ 2 *
        ∫ u, (1 + ‖u‖) ^ 2 * ‖(𝓕 M) u‖) * B := by
  let m : 𝓢(Space3, ℂ) := 𝓕 M
  let Q (u : Space3) := (1 + ‖u‖) ^ 2 * ‖m u‖
  have hQ : Integrable Q := by
    have h0 := (m.integrable (μ := volume)).norm
    have h1 := m.integrable_pow_mul volume 1
    have h2 := m.integrable_pow_mul volume 2
    apply (h0.add ((h1.const_mul 2).add h2)).congr
    exact .of_forall fun u => by simp only [Q, Pi.add_apply, pow_one]; ring
  have ha' := ha₀.trans_le ha.1
  let C := (max 1 a₁) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hInt : Integrable (fun x => Q (y + a • x)) := by
    rw [show (fun x => Q (y + a • x)) = (fun u => Q (u + y)) ∘ (a • id) by
      funext x; simp [add_comm]]
    exact (hQ.comp_add_right y).comp_smul ha'.ne'
  have hBound (x : Space3) :
      (1 + ‖y‖) ^ 2 * ‖f x * m (y + a • x)‖ ≤ (C * B) * Q (y + a • x) := by
    have hTriangle : ‖y‖ ≤ ‖y + a • x‖ + a * ‖x‖ := by
      have h := norm_sub_le (y + a • x) (a • x)
      rwa [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ha'.le] at h
    have hProduct : 1 + ‖y‖ ≤ (max 1 a₁) * (1 + ‖x‖) * (1 + ‖y + a • x‖) := by
      have hmax₁ : 1 ≤ max 1 a₁ := le_max_left _ _
      have hmaxₐ : a ≤ max 1 a₁ := ha.2.trans (le_max_right _ _)
      calc
        _ ≤ (1 + ‖y + a • x‖) + a * ‖x‖ := by linarith only [hTriangle]
        _ ≤ max 1 a₁ * (1 + ‖y + a • x‖) + max 1 a₁ * ‖x‖ :=
          add_le_add (le_mul_of_one_le_left (by positivity) hmax₁)
            (mul_le_mul_of_nonneg_right hmaxₐ (norm_nonneg x))
        _ ≤ _ := by
          nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hmax₁) (norm_nonneg x))
            (norm_nonneg (y + a • x))]
    rw [norm_mul]
    calc
      _ ≤ ((max 1 a₁) * (1 + ‖x‖) * (1 + ‖y + a • x‖)) ^ 2 *
          (‖f x‖ * ‖m (y + a • x)‖) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hProduct 2)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (C * ((1 + ‖x‖) ^ 2 * ‖f x‖)) * Q (y + a • x) := by dsimp only [C, Q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDecay x) hC) (by
        dsimp only [Q]; positivity)
  have hLeft : Integrable (fun x => (1 + ‖y‖) ^ 2 * ‖f x * m (y + a • x)‖) := by
    apply (hInt.const_mul (C * B)).mono'
    · exact (hf.aestronglyMeasurable.mul (m.continuous.comp (by fun_prop)).aestronglyMeasurable).norm.const_mul _
    · exact .of_forall fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hBound x
  have hScale : (∫ x, Q (y + a • x)) = (a ^ 3)⁻¹ * ∫ u, Q u := by
    calc
      _ = ∫ x, (fun u => Q (y + u)) (a • x) := rfl
      _ = (a ^ 3)⁻¹ * ∫ u, Q (y + u) := by
        simpa [Space3, smul_eq_mul] using
          Measure.integral_comp_smul_of_nonneg (volume : Measure Space3)
            (fun u => Q (y + u)) a (hR := ha'.le)
      _ = (a ^ 3)⁻¹ * ∫ u, Q u := by rw [integral_add_left_eq_self]
  rw [scheduledTube_fourier_localize (⇑M) f M.integrable hf a y]
  change (1 + ‖y‖) ^ 2 * ‖∫ x, f x * m (y + a • x)‖ ≤ _
  calc
    _ ≤ (1 + ‖y‖) ^ 2 * ∫ x, ‖f x * m (y + a • x)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ x, (1 + ‖y‖) ^ 2 * ‖f x * m (y + a • x)‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (C * B) * Q (y + a • x) := integral_mono hLeft (hInt.const_mul _) hBound
    _ = (C * B) * ((a ^ 3)⁻¹ * ∫ u, Q u) := by rw [integral_const_mul, hScale]
    _ ≤ (C * B) * ((a₀ ^ 3)⁻¹ * ∫ u, Q u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos ha₀ _) (pow_le_pow_left₀ ha₀.le ha.1 _))
        (integral_nonneg fun _ => by dsimp only [Q]; positivity)) (mul_nonneg hC hB)
    _ = _ := by simp only [Q, m, C]; ring

end QG.Scalar.Fields
