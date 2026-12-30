import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! Weighted growth on the signed interval for the middle rotation. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- A relative velocity at most one half bounds the signed drift and
propagates the initial weighted norm with a factor of two. -/
theorem middle_weighted_motion (m : ℕ) {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    (hHalf : ε ≤ 1/2) (f : ℝ → Amp)
    (hw : ∀ t, Amplitude (weightAmp (labelWeight m) (f t)))
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ g : Amp,
      Amplitude (weightAmp (labelWeight m) g) ∧
      HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L • f u)))
        (ampLp (weightAmp (labelWeight m) g)) t ∧
      normAmp (weightAmp (labelWeight m) g) ≤ L * ε * normAmp (weightAmp (labelWeight m) (f t))) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f t - f 0)) ≤
        2*ε*normAmp (weightAmp (labelWeight m) (f 0)) ∧
      normAmp (weightAmp (labelWeight m) (f t)) ≤ 2*normAmp (weightAmp (labelWeight m) (f 0)) := by
  let w := labelWeight m
  let F (t : ℝ) := ampLp (weightAmp w (L • f t))
  have hScaled (t : ℝ) : F t = L • ampLp (weightAmp w (f t)) := by
    change ampLp (weightAmp w (L • f t)) = _
    rw [weightAmp_real_smul, ampLp_real_smul (hw t)]
  have hNorm (t : ℝ) : ‖F t‖ = L * normAmp (weightAmp w (f t)) := by
    rw [hScaled, norm_smul, Real.norm_of_nonneg hL.le, ampLp_norm (hw t)]
  have hDiff (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : DifferentiableAt ℝ F t :=
    (h t ht).choose_spec.2.1.differentiableAt
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hCont : ContinuousOn (fun t => ‖F t‖) (Icc (-1 : ℝ) 1) :=
    (show ContinuousOn F (Icc (-1 : ℝ) 1) from fun t ht =>
      (hDiff t ht).continuousAt.continuousWithinAt).norm
  obtain ⟨s, hs, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hZero⟩ hCont
  have hSpeed (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖deriv F t‖ ≤ ε * ‖F s‖ := by
    obtain ⟨g, hg, hd, hgN⟩ := h t ht
    change HasDerivAt F _ t at hd
    rw [hd.deriv, ampLp_norm hg]
    calc
      _ ≤ L * ε * normAmp (weightAmp w (f t)) := hgN
      _ = ε * ‖F t‖ := by rw [hNorm]; ring
      _ ≤ ε * ‖F s‖ := mul_le_mul_of_nonneg_left (hMax ht) hε
  have hDrift (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖F t - F 0‖ ≤ ε * ‖F s‖ := by
    have hMean := Convex.norm_image_sub_le_of_norm_deriv_le hDiff hSpeed
      (convex_Icc (-1 : ℝ) 1) hZero ht
    refine hMean.trans (mul_le_of_le_one_right (mul_nonneg hε (norm_nonneg _)) ?_)
    simpa only [sub_zero, Real.norm_eq_abs] using (abs_le.mpr ht)
  have hCap : ‖F s‖ ≤ 2 * ‖F 0‖ := by
    have hTri := norm_add_le (F s - F 0) (F 0)
    rw [sub_add_cancel] at hTri
    have hVelocity := mul_le_mul_of_nonneg_right hHalf (norm_nonneg (F s))
    linarith only [hTri, hDrift s hs, hVelocity]
  intro t ht
  constructor
  · have hDelta := (hDrift t ht).trans (mul_le_mul_of_nonneg_left hCap hε)
    rw [hNorm 0, hScaled t, hScaled 0, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hL.le, ← ampLp_sub (hw t) (hw 0),
      ampLp_norm (amplitude_sub (hw t) (hw 0)), ← weightAmp_sub] at hDelta
    apply le_of_mul_le_mul_left _ hL
    exact hDelta.trans_eq (by ring)
  · have hValue : ‖F t‖ ≤ 2 * ‖F 0‖ := (hMax ht).trans hCap
    rw [hNorm t, hNorm 0] at hValue
    apply le_of_mul_le_mul_left _ hL
    exact hValue.trans_eq (by ring)

end QG.Scalar.Dynamics.Einstein
