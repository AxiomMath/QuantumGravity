import QG.Boson.Removal.Spin
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! The homogeneous norm of the contracted leg at the physical dilation. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel QG.Boson
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-- Weight of the contracted label in the two-removal fibre bound. -/
def responseContractedWeight (k : Space3) : ℝ := ‖k‖ ^ (-8 / 15 : ℝ)

theorem responseContractedWeight_even (k : Space3) :
    responseContractedWeight (-k) = responseContractedWeight k := by
  unfold responseContractedWeight
  rw [norm_neg]

private theorem responseContractedWeight_le (k : Space3) :
    responseContractedWeight k ≤ labelWeight 0 k := by
  unfold responseContractedWeight labelWeight
  simp only [pow_zero, one_mul]
  by_cases hk : k = 0
  · simp [hk]
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  by_cases h : ‖k‖ ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge hn h (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (by norm_num)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hn.le _))

/-- The existing weighted physical label domain supplies the homogeneous
    weighted domain on Lebesgue momentum space. -/
theorem response_contracted_amplitude_valid {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (labelWeight 0) f)) :
    Amplitude (weightAmp responseContractedWeight f) := by
  refine ⟨fun a => (hw.1 a).norm.mono' ?_ ?_, ?_⟩
  · have hm : Measurable (fun k => (responseContractedWeight k : ℂ)) := by
      unfold responseContractedWeight
      fun_prop
    exact hm.aestronglyMeasurable.mul (hf.1 a).aestronglyMeasurable
  · filter_upwards [] with k
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by unfold responseContractedWeight; positivity : 0 ≤ responseContractedWeight k),
      Real.norm_of_nonneg (by unfold labelWeight; positivity : 0 ≤ labelWeight 0 k)]
    exact mul_le_mul_of_nonneg_right (responseContractedWeight_le k) (norm_nonneg _)
  · filter_upwards [hf.2] with k hk
    exact screen_smul (responseContractedWeight k : ℂ) hk

private theorem response_contracted_dilate_eq {L : ℝ} (hL : 0 < L) (f : Amp) :
    weightAmp responseContractedWeight (L • dilate L f) =
      L ^ (23 / 15 : ℝ) • dilate L (weightAmp responseContractedWeight f) := by
  have hp (k : Space3) :
      responseContractedWeight k * L =
        L ^ (23 / 15 : ℝ) * responseContractedWeight (L • k) := by
    unfold responseContractedWeight
    rw [norm_smul, Real.norm_of_nonneg hL.le, Real.mul_rpow hL.le (norm_nonneg _),
      ← mul_assoc, ← Real.rpow_add hL, show (23 / 15 : ℝ) + -8 / 15 = 1 by norm_num, Real.rpow_one,
      mul_comm]
  funext k a
  have hc : (responseContractedWeight k : ℂ) * (L : ℂ) =
      ((L ^ (23 / 15 : ℝ) : ℝ) : ℂ) * (responseContractedWeight (L • k) : ℂ) := by
    exact_mod_cast hp k
  simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, dilate]
  linear_combination ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * f (L • k) a * hc

/-- The physical label \(L\,\mathrm{dilate}_L f\) has homogeneous contracted
    norm exactly \(L^{23/15}\) times its unscaled norm, for every \(L>0\). -/
theorem response_contracted_dilate {L : ℝ} (hL : 0 < L) {f : Amp}
    (hw : Amplitude (weightAmp responseContractedWeight f)) :
    Amplitude (weightAmp responseContractedWeight (L • dilate L f)) ∧
      normAmp (weightAmp responseContractedWeight (L • dilate L f)) =
        L ^ (23 / 15 : ℝ) * normAmp (weightAmp responseContractedWeight f) := by
  rw [response_contracted_dilate_eq hL]
  have hd := dilate_valid hL hw
  refine ⟨line_valid hd _, ?_⟩
  rw [normAmp_real_smul _ hd, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
  simp only [normAmp, dilate_pair hL]

end QG.Scalar.Fields
