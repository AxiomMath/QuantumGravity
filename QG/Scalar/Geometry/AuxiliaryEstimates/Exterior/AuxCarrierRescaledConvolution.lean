import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierEnvelopeSobolev
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowMultipliers
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution

/-! Rescaled cylindrical convolution prices for the original frozen
coefficient, with or without the inverse physical-frequency bracket. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderConvolutionRaw_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution

private theorem cylinderConvolutionRaw_weighted_bound
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g)
    {w a b : PhaseFrequency → ℝ} (hw : Measurable w) (ha : Measurable a) (hb : Measurable b)
    (hw₀ : ∀ p, 0 ≤ w p) (ha₀ : ∀ p, 0 ≤ a p) (hb₀ : ∀ p, 0 ≤ b p)
    {C : ℝ} (hC : 0 ≤ C) (hprod : ∀ p q, w p ≤ C * (a q * b (p - q))) :
    eLpNorm (fun p => (w p : ℂ) * cylinderConvolutionRaw f g p) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal C * (eLpNorm (fun p => (a p : ℂ) * f p) 1 phaseFrequencyMeasure *
        eLpNorm (fun p => (b p : ℂ) * g p) 2 phaseFrequencyMeasure) := by
  let F (p : PhaseFrequency) := (a p : ℂ) * f p
  let G (p : PhaseFrequency) := (b p : ℂ) * g p
  let H (p : PhaseFrequency) := (w p : ℂ) * cylinderConvolutionRaw f g p
  let K := (fun p => ‖F p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖G p‖ₑ)
  have hF : Measurable F := (Complex.continuous_ofReal.measurable.comp ha).mul hf
  have hG : Measurable G := (Complex.continuous_ofReal.measurable.comp hb).mul hg
  have hH : Measurable H := (Complex.continuous_ofReal.measurable.comp hw).mul
    (cylinderConvolutionRaw_measurable hf hg)
  have hpt (p : PhaseFrequency) : ‖H p‖ₑ ≤ ENNReal.ofReal C * ‖K p‖ₑ := by
    change ‖(w p : ℂ) * ∫ q, f q * g (p - q) ∂phaseFrequencyMeasure‖ₑ ≤ _
    rw [← integral_const_mul]
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [enorm_eq_self]
    simp only [K, lconvolution_def, neg_add_eq_sub]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro q
    simp only [← ofReal_norm, F, G, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hw₀ p), Real.norm_of_nonneg (ha₀ q), Real.norm_of_nonneg (hb₀ (p-q))]
    rw [← ENNReal.ofReal_mul (mul_nonneg (ha₀ q) (norm_nonneg _)), ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (C * (a q * b (p-q))) * (‖f q‖ * ‖g (p-q)‖) :=
        mul_le_mul_of_nonneg_right (hprod p q) (by positivity)
      _ = _ := by ring
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hH.aestronglyMeasurable (.of_forall hpt)).trans ?_
  apply mul_le_mul_right
  simpa only [K, eLpNorm_enorm _ hF.aestronglyMeasurable, eLpNorm_enorm _ hG.aestronglyMeasurable] using
    cylinderPositiveConv_L2 hF.enorm hG.enorm

private def envelopeWeight (ε : ℝ) (m : ℕ) (p : PhaseFrequency) : ℝ :=
  (1 + (p.1 : ℝ) ^ 2 + ε ^ 2 * ‖p.2‖ ^ 2) ^ m

private theorem envelopeWeight_measurable (ε : ℝ) (m : ℕ) : Measurable (envelopeWeight ε m) := by
  apply measurable_from_prod_countable_right
  intro l
  exact (show Continuous (fun k : Space3 => (1 + (l : ℝ)^2 + ε^2 * ‖k‖^2)^m) by fun_prop).measurable

private theorem envelopeWeight_nonneg (ε : ℝ) (m : ℕ) (p : PhaseFrequency) :
    0 ≤ envelopeWeight ε m p := by unfold envelopeWeight; positivity

private theorem envelopeWeight_sub_le (ε : ℝ) (m : ℕ) (p q : PhaseFrequency) :
    envelopeWeight ε m p ≤ (2 : ℝ) ^ m * (envelopeWeight ε m q * envelopeWeight ε m (p-q)) := by
  have hInt : (p.1 : ℝ) = (q.1 : ℝ) + ((p-q).1 : ℝ) := by
    change (p.1 : ℝ) = (q.1 : ℝ) + ((p.1 - q.1 : ℤ) : ℝ)
    push_cast
    ring
  have hSp : ‖p.2‖ ≤ ‖q.2‖ + ‖(p-q).2‖ := by
    simpa only [Prod.snd_sub, add_sub_cancel, add_comm] using norm_add_le q.2 (p.2-q.2)
  have hp := pow_le_pow_left₀ (norm_nonneg _) hSp 2
  have hi : (p.1 : ℝ)^2 ≤ 2 * ((q.1 : ℝ)^2 + ((p-q).1 : ℝ)^2) := by
    rw [hInt]
    nlinarith [sq_nonneg ((q.1 : ℝ) - ((p-q).1 : ℝ))]
  have hs : ε^2 * ‖p.2‖^2 ≤ 2 * (ε^2 * ‖q.2‖^2 + ε^2 * ‖(p-q).2‖^2) := by
    have h : ‖p.2‖^2 ≤ 2 * (‖q.2‖^2 + ‖(p-q).2‖^2) := by
      nlinarith only [hp, sq_nonneg (‖q.2‖ - ‖(p-q).2‖)]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ε)]
  have hcross := mul_nonneg
    (show 0 ≤ (q.1 : ℝ)^2 + ε^2 * ‖q.2‖^2 by positivity)
    (show 0 ≤ ((p-q).1 : ℝ)^2 + ε^2 * ‖(p-q).2‖^2 by positivity)
  have hbase : 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2 ≤
      2 * ((1 + (q.1 : ℝ)^2 + ε^2 * ‖q.2‖^2) *
        (1 + ((p-q).1 : ℝ)^2 + ε^2 * ‖(p-q).2‖^2)) := by
    nlinarith only [hi, hs, hcross]
  simpa only [envelopeWeight, mul_pow] using pow_le_pow_left₀ (by positivity) hbase m

private def physicalWeight (Q : ℝ) (p : PhaseFrequency) : ℝ :=
  bracket (shiftedFrequency Q p.1 p.2)

private theorem physicalWeight_measurable (Q : ℝ) : Measurable (physicalWeight Q) := by
  apply measurable_from_prod_countable_right
  intro l
  unfold physicalWeight bracket shiftedFrequency
  exact (show Continuous (fun k : Space3 => √(1 + ‖k + (Q * (l : ℝ)) • axis 2‖ ^ 2)) by fun_prop).measurable

private theorem physicalWeight_pos (Q : ℝ) (p : PhaseFrequency) : 0 < physicalWeight Q p :=
  QG.Geometry.bracket_pos _

private theorem physicalWeight_inverse_sub_le (Q : ℝ) (p q : PhaseFrequency) :
    (physicalWeight Q p)⁻¹ ≤ 3 * (physicalWeight Q q * (physicalWeight Q (p-q))⁻¹) := by
  let v := shiftedFrequency Q p.1 p.2
  let w := shiftedFrequency Q q.1 q.2
  have he : shiftedFrequency Q (p-q).1 (p-q).2 = v - w := by
    dsimp [shiftedFrequency, v, w]
    push_cast
    simp only [mul_sub, sub_smul]
    abel
  have hv : ‖v‖ ≤ bracket v := Real.le_sqrt_of_sq_le (by linarith)
  have hw : ‖w‖ ≤ bracket w := Real.le_sqrt_of_sq_le (by linarith)
  have hb : bracket (v-w) ≤ 1 + ‖v-w‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg (v-w)]⟩
  have h := norm_sub_le v w
  have h₁ : 1 ≤ bracket v := QG.Geometry.one_le_bracket v
  have h₂ : 1 ≤ bracket w := QG.Geometry.one_le_bracket w
  have hp : 0 < bracket v := QG.Geometry.bracket_pos v
  have hq : 0 < bracket (v - w) := QG.Geometry.bracket_pos (v - w)
  unfold physicalWeight
  rw [he]
  change (bracket v)⁻¹ ≤ 3 * (bracket w * (bracket (v - w))⁻¹)
  rw [← mul_assoc, ← div_eq_mul_inv]
  apply (le_div_iff₀ hq).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  nlinarith only [hv, hw, hb, h, h₁, h₂,
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- A fixed coefficient with weighted Fourier L¹ norm acts on the original
rescaled Sobolev space, independently of the carrier and cutoff. -/
theorem eLpNorm_cylinderRescaledMode_convolutionRaw_le (ε : ℝ) (m : ℕ)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (cylinderRescaledMode ε m (fun l k => cylinderConvolutionRaw f g (l,k))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal ((2 : ℝ)^m) *
        (eLpNorm (cylinderRescaledMode ε m (fun l k => f (l,k))) 1 phaseFrequencyMeasure *
          eLpNorm (cylinderRescaledMode ε m (fun l k => g (l,k))) 2 phaseFrequencyMeasure) :=
  cylinderConvolutionRaw_weighted_bound hf hg (envelopeWeight_measurable ε m)
    (envelopeWeight_measurable ε m) (envelopeWeight_measurable ε m)
    (envelopeWeight_nonneg ε m) (envelopeWeight_nonneg ε m) (envelopeWeight_nonneg ε m)
    (by positivity) (envelopeWeight_sub_le ε m)

/-- The physical inverse bracket can be put on the differentiated input
when the frozen multiplier pays one physical bracket in Fourier L¹. -/
theorem eLpNorm_cylinderRescaledMode_divided_convolutionRaw_le (ε Q : ℝ) (m : ℕ)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q (fun l k =>
      cylinderConvolutionRaw f g (l,k)))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (3 * (2 : ℝ)^m) *
        (eLpNorm (fun p => (bracket (shiftedFrequency Q p.1 p.2) : ℂ) *
          cylinderRescaledMode ε m (fun l k => f (l,k)) p) 1 phaseFrequencyMeasure *
          eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q (fun l k => g (l,k))))
            2 phaseFrequencyMeasure) := by
  let W := envelopeWeight ε m
  let V := physicalWeight Q
  have hW := envelopeWeight_measurable ε m
  have hV := physicalWeight_measurable Q
  have hW₀ := envelopeWeight_nonneg ε m
  have hV₀ (p) : 0 ≤ V p := (physicalWeight_pos Q p).le
  have hW' : Measurable (fun p => W p * (V p)⁻¹) := hW.mul hV.inv
  have hV' : Measurable (fun p => V p * W p) := hV.mul hW
  have hp (p) : 0 ≤ W p * (V p)⁻¹ := mul_nonneg (hW₀ p) (inv_nonneg.mpr (hV₀ p))
  have hq (p) : 0 ≤ V p * W p := mul_nonneg (hV₀ p) (hW₀ p)
  have h := cylinderConvolutionRaw_weighted_bound hf hg hW' hV' hW' hp hq hp
    (C := 3 * (2 : ℝ)^m) (by positivity) (by
      intro p q
      calc
        _ ≤ ((2 : ℝ)^m * (W q * W (p-q))) * (3 * (V q * (V (p-q))⁻¹)) :=
          mul_le_mul (envelopeWeight_sub_le ε m p q) (physicalWeight_inverse_sub_le Q p q)
            (inv_nonneg.mpr (hV₀ p))
            (mul_nonneg (by positivity) (mul_nonneg (hW₀ q) (hW₀ (p-q))))
        _ = _ := by ring)
  change eLpNorm (fun p => (W p : ℂ) * ((V p : ℂ)⁻¹ * cylinderConvolutionRaw f g p))
    2 phaseFrequencyMeasure ≤ ENNReal.ofReal (3 * (2 : ℝ)^m) *
      (eLpNorm (fun p => (V p : ℂ) * ((W p : ℂ) * f p)) 1 phaseFrequencyMeasure *
        eLpNorm (fun p => (W p : ℂ) * ((V p : ℂ)⁻¹ * g p)) 2 phaseFrequencyMeasure)
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc] using h

/-- The rescaled Young estimate for the actual cylindrical convolution
operator used in the projected equation. -/
theorem eLpNorm_cylinderRescaledMode_convolution_le (ε : ℝ) (m : ℕ)
    (f : CylinderL1) (g : CylinderL2) :
    eLpNorm (cylinderRescaledMode ε m (fun l k => cylinderConvolution f g (l,k))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal ((2 : ℝ)^m) *
        (eLpNorm (cylinderRescaledMode ε m (fun l k => f (l,k))) 1 phaseFrequencyMeasure *
          eLpNorm (cylinderRescaledMode ε m (fun l k => g (l,k))) 2 phaseFrequencyMeasure) := by
  refine (eLpNorm_congr_ae ((cylinderConvolution_ae f g).mono fun p hp => ?_)).le.trans
    (eLpNorm_cylinderRescaledMode_convolutionRaw_le ε m
      (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable)
  simp only [cylinderRescaledMode, hp]

/-- The inverse-shifted-bracket estimate for the actual cylindrical
convolution operator, uniform in the shifted carrier frequency. -/
theorem eLpNorm_cylinderRescaledMode_divided_convolution_le (ε Q : ℝ) (m : ℕ)
    (f : CylinderL1) (g : CylinderL2) :
    eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q (fun l k =>
      cylinderConvolution f g (l,k)))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (3 * (2 : ℝ)^m) *
        (eLpNorm (fun p => (bracket (shiftedFrequency Q p.1 p.2) : ℂ) *
          cylinderRescaledMode ε m (fun l k => f (l,k)) p) 1 phaseFrequencyMeasure *
          eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q (fun l k => g (l,k))))
            2 phaseFrequencyMeasure) := by
  refine (eLpNorm_congr_ae ((cylinderConvolution_ae f g).mono fun p hp => ?_)).le.trans
    (eLpNorm_cylinderRescaledMode_divided_convolutionRaw_le ε Q m
      (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable)
  simp only [cylinderRescaledMode, carrierDividedMode, hp]

end QG.Scalar.Geometry.AuxiliaryPrice
