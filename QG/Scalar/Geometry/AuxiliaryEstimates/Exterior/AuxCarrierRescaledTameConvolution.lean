import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledConvolution

/-! A two-sided rescaled Fourier estimate puts high derivatives on
only one factor, with unweighted Fourier L¹ on the other. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private envelopeWeight envelopeWeight_measurable envelopeWeight_nonneg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledConvolution
open private cylinderConvolutionRaw_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution

private local instance carrierTameConvolutionSFinite : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private local instance carrierTameConvolutionRightInvariant : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

private local instance carrierTameConvolutionNegInvariant : phaseFrequencyMeasure.IsNegInvariant := by
  constructor
  change ((Measure.count : Measure ℤ).prod (volume : Measure Space3)).map
    (Prod.map Neg.neg Neg.neg) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg]
  simp only [Measure.map_neg_eq_self]
  rfl

private theorem envelopeWeight_sub_le_add (ε : ℝ) (m : ℕ) (p q : PhaseFrequency) :
    envelopeWeight ε m p ≤ (4 : ℝ)^m * (envelopeWeight ε m q + envelopeWeight ε m (p-q)) := by
  have hInt : (p.1 : ℝ) = (q.1 : ℝ) + ((p-q).1 : ℝ) := by
    change (p.1 : ℝ) = (q.1 : ℝ) + ((p.1 - q.1 : ℤ) : ℝ)
    push_cast
    ring
  have hSp : ‖p.2‖ ≤ ‖q.2‖ + ‖(p-q).2‖ := by
    simpa only [Prod.snd_sub, add_sub_cancel, add_comm] using norm_add_le q.2 (p.2-q.2)
  have hi : (p.1 : ℝ)^2 ≤ 2 * ((q.1 : ℝ)^2 + ((p-q).1 : ℝ)^2) := by
    rw [hInt]
    nlinarith [sq_nonneg ((q.1 : ℝ) - ((p-q).1 : ℝ))]
  have hs : ε^2 * ‖p.2‖^2 ≤ 2 * (ε^2 * ‖q.2‖^2 + ε^2 * ‖(p-q).2‖^2) := by
    have h : ‖p.2‖^2 ≤ 2 * (‖q.2‖^2 + ‖(p-q).2‖^2) := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hSp 2, sq_nonneg (‖q.2‖ - ‖(p-q).2‖)]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ε)]
  let w := envelopeWeight ε 1
  have hsum : w p ≤ 2 * (w q + w (p-q)) := by
    simp only [w, envelopeWeight, pow_one]
    linarith only [hi, hs]
  have hmax : w p ≤ 4 * max (w q) (w (p-q)) := by
    apply hsum.trans
    linarith only [le_max_left (w q) (w (p-q)), le_max_right (w q) (w (p-q))]
  have h := pow_le_pow_left₀ (envelopeWeight_nonneg ε 1 p) hmax m
  have hw (x : PhaseFrequency) : w x ^ m = envelopeWeight ε m x := by simp [w, envelopeWeight]
  rw [hw, mul_pow] at h
  rcases le_total (w q) (w (p-q)) with hq | hq
  · rw [max_eq_right hq, hw] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (envelopeWeight_nonneg ε m q)) (by positivity))
  · rw [max_eq_left hq, hw] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (envelopeWeight_nonneg ε m (p-q))) (by positivity))

private theorem carrierPositiveConvolution_comm (F G : PhaseFrequency → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    F ⋆ₗ[phaseFrequencyMeasure] G = G ⋆ₗ[phaseFrequencyMeasure] F := by
  funext p
  simp only [lconvolution_def, neg_add_eq_sub]
  have hpres : MeasurePreserving (fun q : PhaseFrequency => p-q)
      phaseFrequencyMeasure phaseFrequencyMeasure := by
    simpa [sub_eq_add_neg, add_comm, Function.comp_def] using
      (measurePreserving_add_right phaseFrequencyMeasure p).comp
        (Measure.measurePreserving_neg phaseFrequencyMeasure)
  have hf : Measurable (fun y : PhaseFrequency => G y * F (p-y)) :=
    hG.mul (hF.comp (measurable_const.sub measurable_id))
  rw [← hpres.lintegral_comp hf]
  simp only [sub_sub_cancel, mul_comm]

set_option maxHeartbeats 1600000 in
/-- The high rescaled Fourier norm can fall on either factor, with no
spatial-scale loss in its multiplier. Both measures are the original
spatial Lebesgue measure times angular counting measure. -/
theorem eLpNorm_cylinderRescaledMode_convolutionRaw_tame_le (ε : ℝ) (m : ℕ)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (cylinderRescaledMode ε m (fun l k => cylinderConvolutionRaw f g (l,k))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal ((4 : ℝ)^m) *
        (eLpNorm f 1 phaseFrequencyMeasure *
          eLpNorm (cylinderRescaledMode ε m (fun l k => g (l,k))) 2 phaseFrequencyMeasure +
        eLpNorm g 1 phaseFrequencyMeasure *
          eLpNorm (cylinderRescaledMode ε m (fun l k => f (l,k))) 2 phaseFrequencyMeasure) := by
  let w := envelopeWeight ε m
  let Vf (p : PhaseFrequency) := (w p : ℂ) * f p
  let Vg (p : PhaseFrequency) := (w p : ℂ) * g p
  let H (p : PhaseFrequency) := (w p : ℂ) * cylinderConvolutionRaw f g p
  let A := (fun p => ‖f p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖Vg p‖ₑ)
  let B := (fun p => ‖Vf p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖g p‖ₑ)
  have hW := envelopeWeight_measurable ε m
  have hnon (p : PhaseFrequency) : 0 ≤ w p := envelopeWeight_nonneg ε m p
  have hVf : Measurable Vf := (Complex.continuous_ofReal.measurable.comp hW).mul hf
  have hVg : Measurable Vg := (Complex.continuous_ofReal.measurable.comp hW).mul hg
  have hH : Measurable H := (Complex.continuous_ofReal.measurable.comp hW).mul (cylinderConvolutionRaw_measurable hf hg)
  have hA : Measurable A := measurable_lconvolution phaseFrequencyMeasure hf.enorm hVg.enorm
  have hB : Measurable B := measurable_lconvolution phaseFrequencyMeasure hVf.enorm hg.enorm
  have hA' := cylinderPositiveConv_L2 hf.enorm hVg.enorm
  have hB' := cylinderPositiveConv_L2 hg.enorm hVf.enorm
  have hpt (p : PhaseFrequency) : ‖H p‖ₑ ≤ ENNReal.ofReal ((4 : ℝ)^m) * ‖(A+B) p‖ₑ := by
    change ‖(w p : ℂ) * ∫ q, f q * g (p-q) ∂phaseFrequencyMeasure‖ₑ ≤ _
    rw [← integral_const_mul]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [A, B, Pi.add_apply, enorm_eq_self, lconvolution_def, neg_add_eq_sub]
    have hm : Measurable (fun q : PhaseFrequency => ‖f q‖ₑ * ‖Vg (p-q)‖ₑ) :=
      hf.enorm.mul (hVg.enorm.comp (measurable_const.sub measurable_id))
    rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro q
    simp only [← ofReal_norm, Vf, Vg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hnon p), Real.norm_of_nonneg (hnon q),
      Real.norm_of_nonneg (hnon (p-q))]
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (hnon q) (norm_nonneg _)),
      ← ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) (mul_nonneg (hnon (p-q)) (norm_nonneg _)))
        (mul_nonneg (mul_nonneg (hnon q) (norm_nonneg _)) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((4 : ℝ)^m * (w q+w (p-q))) * (‖f q‖ * ‖g (p-q)‖) :=
        mul_le_mul_of_nonneg_right (envelopeWeight_sub_le_add ε m p q) (by positivity)
      _ = _ := by ring
  change eLpNorm H 2 phaseFrequencyMeasure ≤ ENNReal.ofReal ((4 : ℝ)^m) *
    (eLpNorm f 1 phaseFrequencyMeasure * eLpNorm Vg 2 phaseFrequencyMeasure +
      eLpNorm g 1 phaseFrequencyMeasure * eLpNorm Vf 2 phaseFrequencyMeasure)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hH.aestronglyMeasurable (.of_forall hpt)).trans ?_
  apply mul_le_mul_right
  apply (eLpNorm_add_le (by norm_num)).trans
  apply add_le_add
  · change eLpNorm A 2 phaseFrequencyMeasure ≤ _
    simpa only [A, eLpNorm_enorm _ hf.aestronglyMeasurable, eLpNorm_enorm _ hVg.aestronglyMeasurable] using hA'
  · rw [show B = (fun p => ‖g p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖Vf p‖ₑ) from
      carrierPositiveConvolution_comm _ _ hVf.enorm hg.enorm]
    simpa only [eLpNorm_enorm _ hg.aestronglyMeasurable, eLpNorm_enorm _ hVf.aestronglyMeasurable] using hB'

end QG.Scalar.Geometry.AuxiliaryPrice
