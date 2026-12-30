import QG.Scalar.Fields.Operators.Frequency
import QG.Scalar.Geometry.Normalization.LabelDilation

/-! Quantitative dilation of the weighted cut-Weyl labels. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Boson QG.Scalar.Geometry
open private labelWeight_dilation_bound from QG.Scalar.Geometry.Normalization.LabelDilation
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

/-- Physical dilation of an already weighted amplitude costs at most the
three-quarters power of the dilation, uniformly at each label order. -/
theorem dilate_labelWeightedNorm_le (m : ℕ) {L : ℝ} (hL : 1 ≤ L)
    {f : Amp} (hf : Amplitude f) (hw : Amplitude (weightAmp (labelWeight m) f)) :
    normAmp (weightAmp (labelWeight m) (dilate L f)) ≤
      L ^ (3 / 4 : ℝ) * normAmp (weightAmp (labelWeight m) f) := by
  have hLp := zero_lt_one.trans_le hL
  let C := L ^ (3 / 4 : ℝ)
  let g := dilate L (weightAmp (labelWeight m) f)
  have hg : Amplitude g := dilate_valid hLp hw
  have hC : 0 ≤ C := Real.rpow_nonneg hLp.le _
  have hNorm : normAmp ((C : ℂ) • g) = C * normAmp (weightAmp (labelWeight m) f) := by
    rw [← ampLp_norm (amplitude_smul _ hg), ampLp_smul _ hg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hC, ampLp_norm hg]
    congr 1
    simp only [g, normAmp, dilate_pair hLp]
  rw [← hNorm]
  apply normAmp_le_of_component_le (labelWeight_dilate_valid m hLp hf hw)
    (amplitude_smul _ hg)
  intro k i
  have hw₁ : 0 ≤ labelWeight m k := by unfold labelWeight; positivity
  have hw₂ : 0 ≤ labelWeight m (L • k) := by unfold labelWeight; positivity
  have hW := labelWeight_dilation_bound m hLp k
  rw [max_eq_left (inv_le_one_of_one_le₀ hL), one_pow,
    max_eq_right (Real.one_le_rpow hL (by norm_num)), one_mul] at hW
  simp only [g, weightAmp, dilate, Pi.smul_apply, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hw₁, Real.norm_of_nonneg hw₂, Real.norm_of_nonneg hC]
  calc
    _ ≤ (C * labelWeight m (L • k)) * (‖L ^ (3 / 2 : ℝ)‖ * ‖f (L • k) i‖) :=
      mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by ring

end QG.Scalar.Integration
