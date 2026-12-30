import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangent

/-! Norm estimates for the amplitude labels of a pure quadratic Wick action. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (amplitudePoint)
open private quadraticCorrection quadraticCorrection_bound quadraticTangentMap_apply
  quadraticTangent_point from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangent

set_option autoImplicit false

/-- The change of the amplitude label is bounded by the shear time and the
bilinear bound on the Wick kernel. -/
theorem quadratic_label_delta (P : WickForm) (hLin : P.L = 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u v : realFrameSpace, |P.B u v| ≤ K * ‖u‖ * ‖v‖) (t : ℝ) {a : Amp}
    (ha : Amplitude a) :
    normAmp (P.quadraticShearLabel t a - a) ≤ 4 * |t| * K * normAmp a := by
  have hb := P.quadraticShearLabel_valid t ha
  have hPoint : amplitudePoint hb =
      amplitudePoint ha + (-2*t) • quadraticCorrection P (amplitudePoint ha) :=
    (quadraticTangent_point P hLin t ha).symm.trans (quadraticTangentMap_apply P t (amplitudePoint ha))
  have hSub : amplitudePoint (amplitude_sub hb ha) = amplitudePoint hb - amplitudePoint ha :=
    Subtype.ext (ampLp_sub hb ha)
  rw [← ampLp_norm (amplitude_sub hb ha)]
  change ‖amplitudePoint (amplitude_sub hb ha)‖ ≤ 4 * |t| * K * normAmp a
  rw [hSub, hPoint, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (2 * |t|) * (2 * K * ‖amplitudePoint ha‖) :=
      mul_le_mul_of_nonneg_left (quadraticCorrection_bound P hK h _) (by positivity)
    _ = _ := by
      change (2 * |t|) * (2 * K * ‖ampLp a‖) = _
      rw [ampLp_norm ha]
      ring

/-- The amplitude label grows by at most one plus the quadratic shear bound. -/
theorem quadratic_label_bound (P : WickForm) (hLin : P.L = 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u v : realFrameSpace, |P.B u v| ≤ K * ‖u‖ * ‖v‖) (t : ℝ) {a : Amp}
    (ha : Amplitude a) :
    normAmp (P.quadraticShearLabel t a) ≤ (1 + 4 * |t| * K) * normAmp a := by
  have hb := P.quadraticShearLabel_valid t ha
  calc
    _ ≤ normAmp (P.quadraticShearLabel t a - a) + normAmp a := by
      rw [← ampLp_norm hb, ← ampLp_norm ha, ← ampLp_norm (amplitude_sub hb ha), ampLp_sub hb ha]
      simpa only [sub_zero] using
        norm_sub_le_norm_sub_add_norm_sub (ampLp (P.quadraticShearLabel t a)) (ampLp a) 0
    _ ≤ 4 * |t| * K * normAmp a + normAmp a :=
      add_le_add (quadratic_label_delta P hLin hK h t ha) le_rfl
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
