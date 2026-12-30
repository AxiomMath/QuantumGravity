import QG.Scalar.Dynamics.Einstein.Response.ResponseCurve
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftOperator
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftPrice
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUndo

/-! The fitted shear and its inverse preserve the response curve bounds. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private ampLp_real_smul weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {G L : ℕ → ℝ} {x : ℕ → ℝ → Amp}

private theorem response_curve_signed (h : ResponseCurve G x) (A : Shear c)
    (hG : ∀ n, 1 ≤ G n) (hL : Tendsto L atTop atTop) (s : ℝ) (hs : |s| ≤ 1) :
    ResponseCurve G (fun n t => x n t + s • (scaleKickCentre A (L n) (x n t) - x n t)) := by
  let y (n : ℕ) (t : ℝ) := x n t + s • (scaleKickCentre A (L n) (x n t) - x n t)
  have hData (m : ℕ) : ∃ K ≥ (0 : ℝ), ∀ (n : ℕ), 0 < L n →
      ∃ B : RealFrameAmbient →L[ℝ] RealFrameAmbient →L[ℝ] RealFrameAmbient, ‖B‖ ≤ K ∧
        ∀ (t : ℝ), Amplitude (x n t) →
          (∀ j, Amplitude (weightAmp (labelWeight j) (x n t))) →
          Amplitude (y n t) ∧ Amplitude (weightAmp (labelWeight m) (y n t)) ∧
            responseLabel m (x n t) + B (responseLabel (m+2) (x n t))
              (responseLabel (m+2) (x n t)) = responseLabel m (y n t) := by
    obtain ⟨K, hK, hOperator⟩ := response_drift_operator A m
    obtain ⟨_, _, hDrift⟩ := kick_drift_weight A m
    refine ⟨K, hK, fun n hn => ?_⟩
    obtain ⟨B, hB, hDiag⟩ := hOperator hn
    refine ⟨s • B, ?_, fun t hf hw => ?_⟩
    · refine (ContinuousLinearMap.opNorm_smul_le s B).trans ?_
      rw [Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg B) hs).trans hB
    have hd := hDrift hn hf (hw (m+2))
    have he := hDiag hf (hw (m+2))
    dsimp only [y]
    rw [scaleKickCentre, dite_eq_left hn]
    refine ⟨amplitude_add hf (line_valid hd.1 s), ?_, ?_⟩
    · rw [weighted_amp_add, weightAmp_real_smul]
      exact amplitude_add (hw m) (line_valid hd.2.1 s)
    · unfold responseLabel
      rw [weighted_amp_add, weightAmp_real_smul, ampLp_add (hw m) (line_valid hd.2.1 s),
        ampLp_real_smul hd.2.1, smul_apply, smul_apply, he]
  change ResponseCurve G y
  refine ⟨?_, fun m => ?_⟩
  · obtain ⟨_, _, hBase⟩ := hData 0
    filter_upwards [h.regular, hL.eventually_gt_atTop 0] with n hr hn
    obtain ⟨_, _, hBare⟩ := hBase n hn
    intro u hu
    exact ⟨(hBare u (hr u hu).1 (fun j => ((hr u hu).2 j).1)).1, fun m => by
      obtain ⟨_, _, hAt⟩ := hData m
      obtain ⟨B, _, hRep⟩ := hAt n hn
      have he : (fun t => responseLabel m (x n t) + B (responseLabel (m+2) (x n t))
          (responseLabel (m+2) (x n t))) =ᶠ[𝓝 u] (fun t => responseLabel m (y n t)) :=
        (response_near hu).mono fun t ht =>
          (hRep t (hr t ht).1 (fun j => ((hr t ht).2 j).1)).2.2
      have hz := ((hr u hu).2 (m+2)).2
      have hq := ((B.contDiff.contDiffAt).comp u hz).clm_apply hz
      exact ⟨(hRep u (hr u hu).1 (fun j => ((hr u hu).2 j).1)).2.1,
        (((hr u hu).2 m).2.add hq).congr_of_eventuallyEq he.symm⟩⟩
  · obtain ⟨D, hD, hPrice⟩ := h.price m
    obtain ⟨E, hE, hInput⟩ := h.price (m+2)
    obtain ⟨K, hK, hAt⟩ := hData m
    refine ⟨D + 8 * K * E^2, by positivity, ?_⟩
    filter_upwards [h.regular, hL.eventually_gt_atTop 0, hPrice, hInput] with n hr hn hp hi
    obtain ⟨B, hB, hRep⟩ := hAt n hn
    intro u hu
    have he : (fun t => responseLabel m (x n t) + B (responseLabel (m+2) (x n t))
        (responseLabel (m+2) (x n t))) =ᶠ[𝓝 u] (fun t => responseLabel m (y n t)) :=
      (response_near hu).mono fun t ht =>
        (hRep t (hr t ht).1 (fun j => ((hr t ht).2 j).1)).2.2
    have hUnit := hu.le.trans (response_width_le (hG n))
    exact ((hp u hu).add ((hi u hu).bilinear B hB (hG n) hE hUnit)).congr he

private theorem response_curve_signed_quadratic (h : ResponseCurve G x) (A : Shear c)
    (hG : ∀ n, 1 ≤ G n) (hL : Tendsto L atTop atTop) (s : ℝ) (hs : |s| ≤ 1) :
    ∀ᶠ n in atTop, ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      normAmp (weightAmp (labelWeight 1)
        (x n t + s • (scaleKickCentre A (L n) (x n t) - x n t) - x n t)) ≤ K * t^2 := by
  obtain ⟨D, _, hSize⟩ := h.size 3
  obtain ⟨K, hK, hDrift⟩ := kick_drift_weight A 1
  filter_upwards [h.regular, hSize, hL.eventually_gt_atTop 0] with n hr hb hn
  refine ⟨K * D^2, ?_⟩
  have hzero : |(0 : ℝ)| < responseWidth (G n) := by
    simpa only [abs_zero] using response_width_pos (hG n)
  filter_upwards [response_near hzero] with t ht
  have hd := hDrift hn (hr t ht).1 ((hr t ht).2 3).1
  let d := responseLargeKickCenterLabel A hn (x n t) - x n t
  have hNonneg : 0 ≤ normAmp (weightAmp (labelWeight 1) d) := Real.sqrt_nonneg _
  have hNorm := (hd.2.2).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb t ht) 2) hK)
  rw [add_sub_cancel_left, scaleKickCentre, dite_eq_left hn]
  change normAmp (weightAmp (labelWeight 1) (s • d)) ≤ _
  rw [weightAmp_real_smul, ← ampLp_norm (line_valid hd.2.1 s), ampLp_real_smul hd.2.1,
    norm_smul, Real.norm_eq_abs, ampLp_norm hd.2.1]
  calc
    _ ≤ normAmp (weightAmp (labelWeight 1) d) := mul_le_of_le_one_left hNonneg hs
    _ ≤ K * (D * |t|)^2 := hNorm
    _ = K * D^2 * t^2 := by rw [mul_pow, sq_abs, mul_assoc]

theorem ResponseCurve.shear (h : ResponseCurve G x) (A : Shear c)
    (hG : ∀ n, 1 ≤ G n) (hL : Tendsto L atTop atTop) :
    ResponseCurve G (fun n t => scaleKickCentre A (L n) (x n t)) := by
  simpa only [one_smul, add_sub_cancel] using response_curve_signed h A hG hL 1 (by norm_num)

theorem ResponseCurve.undo (h : ResponseCurve G x) (A : Shear c)
    (hG : ∀ n, 1 ≤ G n) (hL : Tendsto L atTop atTop) :
    ResponseCurve G (fun n t => responseUndo A (L n) (x n t)) := by
  simpa only [responseUndo, neg_one_smul, sub_eq_add_neg] using
    response_curve_signed h A hG hL (-1) (by norm_num)

theorem ResponseCurve.shear_quadratic (h : ResponseCurve G x) (A : Shear c)
    (hG : ∀ n, 1 ≤ G n) (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), normAmp (weightAmp (labelWeight 1)
      (scaleKickCentre A (L n) (x n t) - x n t)) ≤ K * t^2 := by
  simpa only [one_smul, add_sub_cancel] using
    response_curve_signed_quadratic h A hG hL 1 (by norm_num)

theorem ResponseCurve.undo_quadratic (h : ResponseCurve G x) (A : Shear c)
    (hG : ∀ n, 1 ≤ G n) (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), normAmp (weightAmp (labelWeight 1)
      (responseUndo A (L n) (x n t) - x n t)) ≤ K * t^2 := by
  simpa only [responseUndo, neg_one_smul, sub_eq_add_neg] using
    response_curve_signed_quadratic h A hG hL (-1) (by norm_num)

end QG.Scalar.Dynamics.Einstein
