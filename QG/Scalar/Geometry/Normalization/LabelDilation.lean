import QG.Boson.LabelBounds
import QG.Boson.LegActions

/-! The label-weight domain is invariant under positive dilations. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Geometry

open ScalarModel Boson

private theorem labelWeight_nonneg (m : ℕ) (k : Space3) : 0 ≤ labelWeight m k := by
  unfold labelWeight
  positivity

private theorem labelWeight_dilation_bound (m : ℕ) {L : ℝ} (hL : 0 < L) (k : Space3) :
    labelWeight m k ≤ (max 1 L⁻¹ ^ m * max 1 (L ^ (3 / 4 : ℝ))) *
      labelWeight m (L • k) := by
  let A := max 1 L⁻¹
  let B := max 1 (L ^ (3 / 4 : ℝ))
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hscale : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
  have hnorm : 1 + ‖k‖ ≤ A * (1 + ‖L • k‖) := by
    have hR : ‖k‖ = L⁻¹ * ‖L • k‖ := by rw [hscale, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (hR.le.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg _)))
  have hIR : ‖k‖ ^ (-3 / 4 : ℝ) = L ^ (3 / 4 : ℝ) * ‖L • k‖ ^ (-3 / 4 : ℝ) := by
    rw [hscale, Real.mul_rpow hL.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hL]
    norm_num
  have hinfrared : 1 + ‖k‖ ^ (-3 / 4 : ℝ) ≤ B * (1 + ‖L • k‖ ^ (-3 / 4 : ℝ)) := by
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (hIR.le.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)))
  unfold labelWeight
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hnorm m) hinfrared (by positivity)
    (by positivity)).trans_eq ?_
  rw [mul_pow]
  change A ^ m * (1 + ‖L • k‖) ^ m * (B * (1 + ‖L • k‖ ^ (-3 / 4 : ℝ))) =
    (A ^ m * B) * ((1 + ‖L • k‖) ^ m * (1 + ‖L • k‖ ^ (-3 / 4 : ℝ)))
  ac_rfl

/-- A positive dilation preserves every label weight at the same order. -/
theorem labelWeight_dilate_valid (m : ℕ) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hw : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (labelWeight m) (dilate L f)) := by
  let C : ℝ := max 1 L⁻¹ ^ m * max 1 (L ^ (3 / 4 : ℝ))
  have hd := dilate_valid hL hf
  have hwd := dilate_valid hL hw
  refine ⟨fun i => ?_, ?_⟩
  · refine ((hwd.1 i).norm.const_mul C).mono' ?_ (Eventually.of_forall fun k => ?_)
    · exact (LabelBounds.measurable_labelWeight m).complex_ofReal.aestronglyMeasurable.mul
        (hd.1 i).aestronglyMeasurable
    · change ‖weightAmp (labelWeight m) (dilate L f) k i‖ ≤
        C * ‖dilate L (weightAmp (labelWeight m) f) k i‖
      simp only [weightAmp, dilate, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (labelWeight_nonneg m k),
        Real.norm_of_nonneg (labelWeight_nonneg m (L • k)), norm_mul]
      let d := ‖L ^ (3 / 2 : ℝ)‖ * ‖f (L • k) i‖
      calc
        _ = labelWeight m k * d := rfl
        _ ≤ (C * labelWeight m (L • k)) * d :=
          mul_le_mul_of_nonneg_right (labelWeight_dilation_bound m hL k) (by positivity)
        _ = _ := by dsimp only [d]; ring
  · filter_upwards [hd.2] with k hk
    exact screen_smul (labelWeight m k : ℂ) hk

end QG.Scalar.Geometry
