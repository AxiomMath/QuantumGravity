import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierBump
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualBounds

/-! Localization in the envelope space with the actual modulated gradient. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

/-- Multiplication by a phase-independent spatial cutoff in the periodic Fourier chart. -/
def localCarrierMode (χ : Space3 → ℂ) (f : ModeDensity) : ModeDensity :=
  normalizedModeProduct (spatialCutMode χ) f

theorem localCarrierMode_measurable {χ : Space3 → ℂ} {f : ModeDensity}
    (hχ : Measurable χ) (hf : ∀ l, Measurable (f l)) (l : ℤ) :
    Measurable (localCarrierMode χ f l) :=
  normalizedModeProduct_measurable (spatialCutMode_measurable hχ) hf l

private theorem localCarrierMode_eq_reverse (χ : Space3 → ℂ) (f : ModeDensity) :
    localCarrierMode χ f = normalizedModeProduct f (spatialCutMode χ) := by
  funext l k
  unfold localCarrierMode normalizedModeProduct
  rw [modeProduct_spatialCutMode]
  have he : modeProduct f (spatialCutMode χ) l k = modePair f (spatialCutMode χ) l l k := by
    rw [modeProduct, tsum_eq_single l]
    intro m hm
    simp [modePair, spatialCutMode, sub_ne_zero.mpr (Ne.symm hm)]
  rw [he]
  congr 1
  simp only [modePair, sub_self, spatialCutMode, ite_true, convolution_def,
    ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self (fun x => f l x * χ (k - x)) volume k]
  simp only [sub_sub_self, mul_comm]

/-- Localizing an L¹ Fourier configuration gives an L² weighted configuration.
This bound allows the global density to have the zero-mode Newton singularity. -/
theorem localCarrierMode_L1_left {s : ℕ} {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2)
    {χ : Space3 → ℂ} {f : ModeDensity} (hχ : Measurable χ) (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s q (localCarrierMode χ f) ≤ normalizedProductConstant s *
      (modeSourceNorm s 1 f * modeSourceNorm s q (spatialCutMode χ)) := by
  rw [localCarrierMode_eq_reverse]
  rcases hq with rfl | rfl
  · exact normalizedModeYoung_L1 s hf (spatialCutMode_measurable hχ)
  · exact normalizedModeYoung_L2 s hf (spatialCutMode_measurable hχ)

theorem localCarrierMode_L1_right {s : ℕ} {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2)
    {χ : Space3 → ℂ} {f : ModeDensity} (hχ : Measurable χ) (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s q (localCarrierMode χ f) ≤ normalizedProductConstant s *
      (modeSourceNorm s 1 (spatialCutMode χ) * modeSourceNorm s q f) := by
  rcases hq with rfl | rfl
  · exact normalizedModeYoung_L1 s (spatialCutMode_measurable hχ) hf
  · exact normalizedModeYoung_L2 s (spatialCutMode_measurable hχ) hf

theorem carrierMeanMode_localCarrierMode (χ : Space3 → ℂ) (f : ModeDensity) :
    carrierMeanMode (localCarrierMode χ f) = localCarrierMode χ (carrierMeanMode f) := by
  funext l k
  unfold localCarrierMode normalizedModeProduct carrierMeanMode
  by_cases hl : l = 0
  · subst l
    simp only [ite_true, modeProduct_spatialCutMode]
  · simp [hl, modeProduct_spatialCutMode]

/-- Ordinary spatial differentiation of the cutoff's Fourier kernel. -/
def carrierCutDerivative (i : Axis) (χ : Space3 → ℂ) : Space3 → ℂ :=
  fun k => Complex.I * (k i : ℂ) * χ k

private theorem auxModeMultiplier_sub (Q : ℝ) (i : Axis) (l : ℤ) (k x : Space3) :
    auxModeMultiplier Q i l k =
      Complex.I * (x i : ℂ) + auxModeMultiplier Q i l (k - x) := by
  simp only [auxModeMultiplier, PiLp.sub_apply]
  push_cast
  ring

theorem localCarrierMode_modulatedDerivative {χ : Space3 → ℂ} {f : ModeDensity}
    (Q : ℝ) (i : Axis) (hχ : Integrable χ) (hχD : Integrable (carrierCutDerivative i χ))
    (hf : ∀ l, Integrable (f l)) (hfD : ∀ l, Integrable (phaseModeDerivative Q i f l))
    (l : ℤ) :
    phaseModeDerivative Q i (localCarrierMode χ f) l =ᵐ[volume]
      (localCarrierMode (carrierCutDerivative i χ) f + localCarrierMode χ (phaseModeDerivative Q i f)) l := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  filter_upwards [(hχD.convolution_integrand L (hf l)).prod_right_ae,
    (hχ.convolution_integrand L (hfD l)).prod_right_ae] with k hk hk'
  change Integrable (fun x => carrierCutDerivative i χ x * f l (k - x)) at hk
  change Integrable (fun x => χ x * (auxModeMultiplier Q i l (k - x) * f l (k - x))) at hk'
  simp only [phaseModeDerivative, localCarrierMode, Pi.add_apply, normalizedModeProduct,
    modeProduct_spatialCutMode]
  rw [mul_left_comm, ← integral_const_mul, ← mul_add, ← integral_add hk hk']
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by
    rw [auxModeMultiplier_sub Q i l k x]
    simp only [carrierCutDerivative]
    ring

/-- Localizing preserves every phase trace, multiplied by the physical bump. -/
theorem evalMode_localCarrierMode {p : Space3} (β : ContDiffBump p) {s : ℕ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hF : modeSourceNorm s 1 f < ∞)
    (Q t : ℝ) (x : Space3) :
    evalMode Q (localCarrierMode (carrierBumpFourier β) f) t x =
      (β x : ℂ) * evalMode Q f t x := by
  have hχ := (carrierBumpFourier β).continuous.measurable
  have hM : modeSourceNorm s 1 (spatialCutMode (carrierBumpFourier β)) < ∞ := by
    rw [spatialCutMode_norm]
    exact (carrierBumpFourier_weighted_memLp β s 1).eLpNorm_lt_top
  rw [localCarrierMode, normalizedModeProduct_eval Q t x
    (fun l => (spatialCutMode_measurable hχ l).aestronglyMeasurable)
    (fun l => (hf l).aestronglyMeasurable) hM hF, evalMode_carrierBump]

end QG.Scalar.Geometry.AuxiliaryPrice
