import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEnvelopeCompact
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier

/-! Compactness under the normalized Fourier multipliers of localized apertures. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff FourierTransform SchwartzMap

set_option autoImplicit false

open private fourierFactor fourierFactor_ne scaleFrequency from QG.Boson.Labels.Fourier

private abbrev ComplexAperture := 𝓢(Space3, ℂ)

/-- Undo the frequency rescaling and the scalar normalization before Fourier inversion. -/
private def grazingFrequencyInverse : ComplexAperture →L[ℂ] ComplexAperture :=
  (fourierFactor : ℂ)⁻¹ •
    (FourierTransform.fourierInvCLM ℂ ComplexAperture ∘L
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleFrequency.symm)

private theorem grazingFrequencyInverse_right (f : ComplexAperture) :
    grazingComplexFourier (grazingFrequencyInverse f) = f := by
  let rescale := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) scaleFrequency
  let unscale := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) scaleFrequency.symm
  let fourier := FourierTransform.fourierCLM ℂ ComplexAperture
  let inverse := FourierTransform.fourierInvCLM ℂ ComplexAperture
  change (fourierFactor : ℂ) • rescale (fourier ((fourierFactor : ℂ)⁻¹ • inverse (unscale f))) = f
  rw [map_smul, map_smul, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr fourierFactor_ne), one_smul]
  have hFourier : fourier (inverse (unscale f)) = unscale f := by
    change 𝓕 (𝓕⁻ (unscale f)) = unscale f
    exact FourierTransform.fourier_fourierInv_eq (unscale f)
  rw [hFourier]
  ext k
  change f (scaleFrequency.symm (scaleFrequency k)) = f k
  rw [scaleFrequency.symm_apply_apply]

theorem pilotGrazingFrequencyCompact {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    {m : Space3 → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ f ∈ U, ∀ {l : ℝ}, 1 ≤ l →
      ∀ p : Space3, ∃ g ∈ V, ∀ k, grazingComplexFourier g k =
        m (p + l⁻¹ • k) * grazingComplexFourier f k := by
  have hFourier (q : ℕ × ℕ) :
      ∃ B ≥ (0:ℝ), ∀ f ∈ U, schwartzSeminormFamily ℝ Space3 ℂ q (grazingComplexFourier f) ≤ B := by
    have hContinuous :=
      ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm q).comp grazingComplexFourier.continuous
    obtain ⟨B, hB⟩ := hU.bddAbove_image hContinuous.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun f hf => (hB ⟨f,hf,rfl⟩).trans (le_max_right _ _)⟩
  choose B hB₀ hB using hFourier
  have hDerivative (n : ℕ) : ∃ A ≥ (0:ℝ), ∀ x, ‖iteratedFDeriv ℝ n m x‖ ≤ A := by
    obtain ⟨A, hA, hDeriv⟩ := hc.exists_bound_iteratedFDeriv hm n
    exact ⟨A, hA, hDeriv n le_rfl⟩
  choose A hA₀ hA using hDerivative
  let S (q : ℕ × ℕ) :=
    ∑ j ∈ Finset.range (q.2+1), (q.2.choose j : ℝ) * A j * B (q.1,q.2-j)
  obtain ⟨W, hW, hBox⟩ := pilotGrazingEnvelopeCompact S
  refine ⟨grazingFrequencyInverse '' W, hW.image grazingFrequencyInverse.continuous, ?_⟩
  intro f hf l hl p
  have ht₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr (zero_le_one.trans hl)
  have ht₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  let m₀ (x : Space3) := m (p + x)
  let r (x : Space3) := m₀ (l⁻¹ • x)
  have hm₀ : ContDiff ℝ ∞ m₀ := hm.comp (contDiff_const.add contDiff_id)
  have hDeriv (n : ℕ) (x : Space3) : ‖iteratedFDeriv ℝ n r x‖ ≤ A n := by
    have hEq : iteratedFDeriv ℝ n r x =
        (l⁻¹)^n • iteratedFDeriv ℝ n m (p + l⁻¹ • x) := by
      unfold r
      rw [iteratedFDeriv_comp_const_smul l⁻¹ (hm₀.of_le (by simp))]
      exact congrArg (fun v => (l⁻¹)^n • v)
        (iteratedFDeriv_comp_add_left (f := m) n p (l⁻¹ • x))
    rw [hEq, norm_smul, Real.norm_of_nonneg (pow_nonneg ht₀ _)]
    exact (mul_le_mul_of_nonneg_left (hA n _) (pow_nonneg ht₀ _)).trans
      (mul_le_of_le_one_left (hA₀ n) (pow_le_one₀ ht₀ ht₁))
  have hr : r.HasTemperateGrowth := ⟨hm₀.comp (contDiff_id.const_smul l⁻¹),
    fun n => ⟨0, A n, fun x => by simpa only [pow_zero, mul_one] using hDeriv n x⟩⟩
  let b := grazingComplexFourier f
  let v := SchwartzMap.smulLeftCLM ℂ r b
  have hv (q : ℕ × ℕ) : schwartzSeminormFamily ℝ Space3 ℂ q v ≤ S q := by
    obtain ⟨k,n⟩ := q
    apply SchwartzMap.seminorm_le_bound ℝ k n v
      (Finset.sum_nonneg fun j _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hA₀ j)) (hB₀ (k,n-j)))
    intro x
    rw [SchwartzMap.smulLeftCLM_apply hr]
    refine (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_smul_le hr.1 (b.smooth ⊤) x
        (by simp : (n : ℕ∞ω) ≤ ∞)) (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      _ = ((n.choose j : ℝ) * ‖iteratedFDeriv ℝ j r x‖) *
          (‖x‖^k * ‖iteratedFDeriv ℝ (n-j) b x‖) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (hDeriv j x) (Nat.cast_nonneg _))
        ((SchwartzMap.le_seminorm ℝ k (n-j) b x).trans (hB (k,n-j) f hf))
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (hA₀ j))
  refine ⟨grazingFrequencyInverse v, ⟨v, hBox v hv, rfl⟩, fun k => ?_⟩
  rw [grazingFrequencyInverse_right]
  exact SchwartzMap.smulLeftCLM_apply_apply hr b k

end QG.Scalar.Measurements.Stations
