import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicRows

/-! Directional differentiation of actual cutoff and uncut Fourier
readouts along a lifted longitudinal line. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private fderiv_realEnvelopeMode_apply_space fderiv_realEnvelopeMode_apply_phase from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets
open private cutPrice_finite cutDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxRecDepth 3500
set_option maxHeartbeats 2300000

def envelopeLiftedD (Q : ℝ) (f : Space3 × ℝ → ℝ) (p : Space3 × ℝ) : ℝ :=
  fderiv ℝ f p (axis 2,Q)

theorem envelopeLiftedD_realEnvelopeMode (Q : ℝ) (f : ModeDensity)
    (hf : ∀ l, Measurable (f l)) (hF : modeSourceNorm 1 1 f < ⊤) (p : Space3 × ℝ) :
    envelopeLiftedD Q (realEnvelopeMode f) p =
      realEnvelopeMode (phaseModeDerivative Q 2 f) p := by
  have hvec : (axis 2,Q) = ((axis 2,0) : Space3 × ℝ) + Q • ((0,1) : Space3 × ℝ) := by
    simp
  rw [envelopeLiftedD,hvec,map_add,map_smul]
  change envelopeLineD (realEnvelopeMode f) p 2 +
    Q * fderiv ℝ (realEnvelopeMode f) p (0,1) = _
  rw [fderiv_realEnvelopeMode_apply_space hf hF,fderiv_realEnvelopeMode_apply_phase hf hF]
  unfold realEnvelopeMode
  rw [evalMode_liftedDerivative_unshifted_eq (f := f) hf hF Q p.2 p.1 2]
  simp only [ite_true,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem envelopeLiftedD_cylinderCutReadout (Q : ℝ) (n : ℕ) (v : CylinderL2)
    (p : Space3 × ℝ) :
    envelopeLiftedD Q (fun q => (cylinderCutReadout n 0 q.2 q.1 v).re) p =
      (cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 v)).re := by
  simp_rw [cylinderCutReadout_apply]
  have hF : modeSourceNorm 1 1 (fun l ξ => cylinderCut n v (l,ξ)) < (⊤ : ℝ≥0∞) :=
    (cutPrice_finite 1 n v).1
  calc
    _ = realEnvelopeMode (phaseModeDerivative Q 2 (fun l ξ => cylinderCut n v (l,ξ))) p :=
      envelopeLiftedD_realEnvelopeMode Q _ (cutDensity_measurable n v) hF p
    _ = _ := by rw [← cylinderCutReadout_apply, cylinderCutReadout_cutDerivative]; rfl

theorem hasDerivAt_realEnvelopeMode_normalizedLiftedLine (Q : ℝ) (hQ : Q ≠ 0)
    (f : ModeDensity) (hf : ∀ l, Measurable (f l)) (hF : modeSourceNorm 1 1 f < ⊤)
    (p : Space3 × ℝ) :
    HasDerivAt (fun r : ℝ => realEnvelopeMode f (p.1 + (r / Q) • axis 2,p.2 + r))
      (Q⁻¹ * realEnvelopeMode (phaseModeDerivative Q 2 f) p) 0 := by
  let h : Space3 × ℝ := (axis 2,Q)
  have hL : HasDerivAt (fun r : ℝ => p + (r / Q) • h) (Q⁻¹ • h) 0 :=
    by simpa only [one_div] using (((hasDerivAt_id' (0 : ℝ)).div_const Q).smul_const h).const_add p
  have hc := ((contDiff_realEnvelopeMode 1 hf hF).differentiable one_ne_zero p).hasFDerivAt
  have hAt : p + ((0 : ℝ) / Q) • h = p := by simp
  have hD := hc.comp_hasDerivAt_of_eq (0 : ℝ) hL hAt.symm
  rw [map_smul] at hD
  change HasDerivAt (fun r : ℝ => realEnvelopeMode f (p + (r / Q) • h))
    (Q⁻¹ * envelopeLiftedD Q (realEnvelopeMode f) p) 0 at hD
  rw [envelopeLiftedD_realEnvelopeMode Q f hf hF] at hD
  convert hD using 1
  funext r
  congr 1
  ext
  · rfl
  · change p.2 + r = p.2 + r / Q * Q
    rw [div_mul_cancel₀ r hQ]

end QG.Scalar.Geometry.AuxiliaryPrice
