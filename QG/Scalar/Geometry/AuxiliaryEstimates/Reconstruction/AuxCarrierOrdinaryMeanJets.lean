import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJointEnvelopeReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanAngularCompatibility

/-! Ordinary spatial and angular differentiability of the real unshifted
readouts used by the reached phase mean. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private abbrev Envelope := Space3 × ℝ

def realEnvelopeMode (f : ModeDensity) (p : Space3 × ℝ) : ℝ :=
  (evalMode 0 f p.2 p.1).re

theorem contDiff_realEnvelopeMode {f : ModeDensity} (s : ℕ)
    (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm s 1 f < (∞ : ℝ≥0∞)) :
    ContDiff ℝ s (realEnvelopeMode f) :=
  Complex.reCLM.contDiff.comp (contDiff_evalMode_unshifted_joint_of_modeNorm s hf h)

theorem modeSourceNorm_phaseModeDerivative_lt_top {f : ModeDensity} (Q : ℝ) (i : Axis)
    (s : ℕ) (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm (s + 1) 1 f < (∞ : ℝ≥0∞)) :
    modeSourceNorm s 1 (phaseModeDerivative Q i f) < (∞ : ℝ≥0∞) :=
  (modeSourceNorm_phaseModeDerivative_le Q i s hf).trans_lt (ENNReal.mul_lt_top enorm_lt_top h)

private theorem fderiv_realEnvelopeMode_apply_space {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm 1 1 f < (∞ : ℝ≥0∞))
    (p : Envelope) (i : Axis) :
    envelopeLineD (realEnvelopeMode f) p i = realEnvelopeMode (phaseModeDerivative 0 i f) p := by
  let A : Space3 →L[ℝ] Envelope :=
    (ContinuousLinearMap.id ℝ Space3).prod (0 : Space3 →L[ℝ] ℝ)
  have hPath : HasFDerivAt (fun y : Space3 => (y,p.2)) A p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hJoint := ((contDiff_realEnvelopeMode 1 hf h).differentiable one_ne_zero p).hasFDerivAt
  have hF := hJoint.comp p.1 hPath
  have h₀ := phaseFrequencyIntegrable_of_modeNorm hf
    ((modeSourceNorm_order_mono (Nat.zero_le 1) 1 f).trans_lt h)
  have hM := phaseFrequency_firstMoment 0 hf h
  have hSection := ((contDiff_one_evalMode 0 p.2 hf h₀ hM).differentiable one_ne_zero p.1).hasFDerivAt
  have hR := Complex.reCLM.hasFDerivAt.comp p.1 hSection
  have he := congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) (hF.unique hR)
  change envelopeLineD (realEnvelopeMode f) p i =
    (fderiv ℝ (evalMode 0 f p.2) p.1 (axis i)).re at he
  rwa [fderiv_evalMode_apply_axis 0 p.2 p.1 i hf h₀ hM] at he

private theorem fderiv_realEnvelopeMode_apply_phase {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm 1 1 f < (∞ : ℝ≥0∞)) (p : Envelope) :
    fderiv ℝ (realEnvelopeMode f) p (0,1) = realEnvelopeMode (angularModeDerivative f) p := by
  have hPath : HasDerivAt (fun θ : ℝ => (p.1,θ)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have hJoint : HasFDerivAt (realEnvelopeMode f) (fderiv ℝ (realEnvelopeMode f) p) (p.1,p.2) :=
    ((contDiff_realEnvelopeMode 1 hf h).differentiable one_ne_zero p).hasFDerivAt
  have hComp := hJoint.comp_hasDerivAt p.2 hPath
  change HasDerivAt (fun θ => realEnvelopeMode f (p.1,θ)) _ _ at hComp
  exact hComp.unique (hasDerivAt_evalMode_angular_re hf h p.2 p.1)

theorem continuous_realEnvelopeMode_angular {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm 1 1 f < (∞ : ℝ≥0∞)) :
    Continuous (realEnvelopeMode (angularModeDerivative f)) := by
  rw [show realEnvelopeMode (angularModeDerivative f) = _ from
    funext (fderiv_realEnvelopeMode_apply_phase hf h) |>.symm]
  exact ((contDiff_realEnvelopeMode 1 hf h).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem envelopeLineD_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Envelope → ι → E} {p : Envelope} (hF : DifferentiableAt ℝ F p) (i : Axis) (k : ι) :
    envelopeLineD F p i k = envelopeLineD (fun q => F q k) p i := by
  let P : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj k
  change _ = fderiv ℝ (P ∘ F) p (axis i, 0)
  rw [(P.hasFDerivAt.comp p hF.hasFDerivAt).fderiv]
  rfl

theorem envelopeLineD_realEnvelopeMode_pi {ι : Type*} [Fintype ι]
    (f : ι → ModeDensity) (hf : ∀ k l, Measurable (f k l)) (h : ∀ k, modeSourceNorm 1 1 (f k) < (∞ : ℝ≥0∞))
    (p : Space3 × ℝ) (i : Axis) (k : ι) :
    envelopeLineD (fun q j => realEnvelopeMode (f j) q) p i k =
      realEnvelopeMode (phaseModeDerivative 0 i (f k)) p := by
  have hF : ContDiff ℝ 1 (fun (q : Envelope) j => realEnvelopeMode (f j) q) :=
    contDiff_pi.mpr fun j => contDiff_realEnvelopeMode 1 (hf j) (h j)
  rw [envelopeLineD_apply (hF.differentiable one_ne_zero p)]
  exact fderiv_realEnvelopeMode_apply_space (hf k) (h k) p i

theorem envelopeLineD_realEnvelopeMode_spatialRows (f : Axis → Index → ModeDensity)
    (hf : ∀ a b l, Measurable (f a b l)) (h : ∀ a b, modeSourceNorm 1 1 (f a b) < (∞ : ℝ≥0∞))
    (p : Space3 × ℝ) (i a : Axis) (b : Index) :
    envelopeLineD (fun q r k => realEnvelopeMode (f r k) q) p i a b =
      realEnvelopeMode (phaseModeDerivative 0 i (f a b)) p := by
  have hF : ContDiff ℝ 1 (fun (q : Envelope) a b => realEnvelopeMode (f a b) q) :=
    contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => contDiff_realEnvelopeMode 1 (hf a b) (h a b)
  rw [envelopeLineD_apply (hF.differentiable one_ne_zero p)]
  exact envelopeLineD_realEnvelopeMode_pi (f a) (hf a) (h a) p i b

end QG.Scalar.Geometry.AuxiliaryPrice
