import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Joint regularity in the unshifted phase and ordinary spatial
variables on the actual cylindrical Fourier measure. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500

open private phaseIntegrand phaseIntegrand_section from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseFourier

private abbrev Envelope := Space3 × ℝ

private def envelopePairing : Envelope →L[ℝ] Envelope →L[ℝ] ℝ :=
  let X := ContinuousLinearMap.fst ℝ Space3 ℝ
  let Θ := ContinuousLinearMap.snd ℝ Space3 ℝ
  let L : Space3 →L[ℝ] Space3 →L[ℝ] ℝ := innerSL ℝ
  (-(2 * Real.pi)⁻¹) • ((L.bilinearComp X X) + ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp Θ Θ))

/-- Joint regularity of the original Fourier synthesis follows from its
weighted phase-frequency L¹ norm. The Fourier integral identity uses
the pushforward of the original counting-times-Lebesgue measure. -/
theorem contDiff_evalMode_unshifted_joint_of_modeNorm {f : ModeDensity} (s : ℕ)
    (hf : ∀ l, Measurable (f l)) (hS : modeSourceNorm s 1 f < (∞ : ℝ≥0∞)) :
    ContDiff ℝ s (fun p : Space3 × ℝ => evalMode 0 f p.2 p.1) := by
  let ι : PhaseFrequency → Envelope := fun p => (p.2, (p.1 : ℝ))
  let μ := Measure.map ι phaseFrequencyMeasure
  let g : Envelope → ℂ := fun p => f (Int.floor p.2) p.1
  have hι : Measurable ι := measurable_snd.prodMk
    (((measurable_of_countable (f := fun l : ℤ => (l : ℝ))).comp measurable_fst))
  have hg : Measurable g := by
    change Measurable ((fun q : PhaseFrequency => f q.1 q.2) ∘ (fun p : Envelope => (Int.floor p.2, p.1)))
    exact (measurable_from_prod_countable_right hf).comp ((Int.measurable_floor.comp measurable_snd).prodMk measurable_fst)
  have hgι (p : PhaseFrequency) : g (ι p) = f p.1 p.2 := by simp [g,ι]
  have hMoment : ∀ n : ℕ, n ≤ (s : ℕ∞) →
      Integrable (fun p : Envelope => ‖p‖ ^ n * ‖g p‖) μ := by
    intro n hn
    have hm : Measurable (fun p : Envelope => ‖p‖ ^ n * ‖g p‖) :=
      (continuous_norm.measurable.pow_const _).mul hg.norm
    apply (integrable_map_measure hm.aestronglyMeasurable hι.aemeasurable).mpr
    have hSn : modeSourceNorm n 1 f < (∞ : ℝ≥0∞) :=
      (modeSourceNorm_order_mono (by exact_mod_cast hn) 1 f).trans_lt hS
    refine (modeIntegrable_phaseFrequency hf hSn).norm.mono'
      (hm.comp hι).aestronglyMeasurable (.of_forall fun p => ?_)
    have hBracket : 1 ≤ QG.Geometry.bracket p.2 := QG.Geometry.one_le_bracket _
    have hAngular : |(p.1 : ℝ)| ≤ Real.sqrt (1 + (p.1 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hRoot : 1 ≤ Real.sqrt (1 + (p.1 : ℝ)^2) :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    have hSpatial : ‖p.2‖ ≤ QG.Geometry.bracket p.2 := by
      calc
        _ = Real.sqrt (‖p.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
    have hFreq : ‖ι p‖ ≤ Real.sqrt (1 + (p.1 : ℝ) ^ 2) * QG.Geometry.bracket p.2 := by
      rw [Prod.norm_def]
      exact max_le (hSpatial.trans (le_mul_of_one_le_left (by positivity) hRoot))
        (hAngular.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hBracket))
    change ‖‖ι p‖ ^ n * ‖g (ι p)‖‖ ≤ ‖weightedMode n f p.1 p.2‖
    rw [Real.norm_of_nonneg (by positivity), hgι, norm_weightedMode, auxModeWeight]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hFreq _) (norm_nonneg _)
  have hFT := VectorFourier.contDiff_fourierIntegral envelopePairing hMoment
  have hf₀ := phaseFrequencyIntegrable_of_modeNorm hf
    ((modeSourceNorm_order_mono (Nat.zero_le s) 1 f).trans_lt hS)
  have hEq (p : Envelope) :
      evalMode 0 f p.2 p.1 = (auxFourierNormalization : ℂ) *
        VectorFourier.fourierIntegral 𝐞 μ envelopePairing.toLinearMap₁₂ g p := by
    rw [evalMode_eq_phaseFrequencyIntegral 0 p.2 p.1 hf hf₀]
    apply congrArg ((auxFourierNormalization : ℂ) * ·)
    unfold VectorFourier.fourierIntegral
    have hIntegrand : Measurable (fun q : Envelope => 𝐞 (-envelopePairing q p) • g q) := by
      simp only [Circle.smul_def,Real.fourierChar_apply]
      have hCont : Continuous (fun q : Envelope => envelopePairing q p) :=
        envelopePairing.continuous.clm_apply continuous_const
      change Measurable ((fun q : Envelope =>
        Complex.exp (↑(2 * Real.pi * -envelopePairing q p) * Complex.I)) * g)
      exact (show Continuous (fun q : Envelope =>
        Complex.exp (↑(2 * Real.pi * -envelopePairing q p) * Complex.I)) by fun_prop).measurable.mul hg
    change (∫ q : PhaseFrequency, phaseIntegrand 0 p.2 f p.1 q ∂phaseFrequencyMeasure) =
      ∫ v : Envelope, 𝐞 (-envelopePairing v p) • g v ∂Measure.map ι phaseFrequencyMeasure
    rw [integral_map hι.aemeasurable hIntegrand.aestronglyMeasurable]
    apply integral_congr_ae
    refine .of_forall fun q => ?_
    rw [phaseIntegrand_section]
    change _ = 𝐞 (-envelopePairing (ι q) p) • g (ι q)
    rw [hgι, Circle.smul_def, Real.fourierChar_apply]
    have hPair : envelopePairing (ι q) p =
        -(2 * Real.pi)⁻¹ * (⟪q.2, p.1⟫_ℝ + (q.1 : ℝ) * p.2) := by
      unfold envelopePairing
      simp only [smul_apply, add_apply,
        ContinuousLinearMap.bilinearComp_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul]
      rfl
    have hExponent : 2 * Real.pi * -envelopePairing (ι q) p =
        (q.1 : ℝ) * p.2 + ⟪q.2, p.1⟫_ℝ := by
      rw [hPair]
      field_simp [Real.pi_ne_zero]
      ring
    simp only [zero_mul, add_zero, hExponent, cis, smul_eq_mul]
    rw [mul_comm Complex.I]
  have hF := (contDiff_const (c := (auxFourierNormalization : ℂ))).mul hFT
  rw [show (fun p : Envelope => evalMode 0 f p.2 p.1) = _ from funext hEq]
  exact hF

end QG.Scalar.Geometry.AuxiliaryPrice
