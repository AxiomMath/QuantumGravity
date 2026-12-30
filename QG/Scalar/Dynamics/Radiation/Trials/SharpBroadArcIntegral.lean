import QG.Scalar.Dynamics.Einstein.Rotations.MiddleWeightedMotion
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSupport
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityLaws
import QG.Scalar.Integration.Calibration.StationaryScaleDerivative

/-! A signed weighted arc estimate and the real scaling of its cubic speed. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private dilate_real_smul from QG.Scalar.Integration.Calibration.StationaryScaleDerivative

set_option autoImplicit false

theorem broad_arc_integral (m : ℕ) {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (f : ℝ → Amp) {v : Amp} (hv : Amplitude (weightAmp (labelWeight m) v))
    (hw : ∀ t, Amplitude (weightAmp (labelWeight m) (f t)))
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ g : Amp,
      Amplitude (weightAmp (labelWeight m) g) ∧
      HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L • f u)))
        (ampLp (weightAmp (labelWeight m) g)) t ∧
      normAmp (weightAmp (labelWeight m) (g-v)) ≤ L*D) :
    ∀ t ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight m) (f t - f 0 - (t/L) • v)) ≤ D := by
  let w := labelWeight m
  let F (t : ℝ) := ampLp (weightAmp w (L • f t)) - t • ampLp (weightAmp w v)
  have hDeriv (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ∃ u, HasDerivAt F u t ∧ ‖u‖ ≤ L*D := by
    obtain ⟨g, hg, hDiff, hNorm⟩ := h t ht
    have hLine : HasDerivAt (fun s : ℝ => s • ampLp (weightAmp w v))
        (ampLp (weightAmp w v)) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (ampLp (weightAmp w v))
    refine ⟨_, hDiff.sub hLine, ?_⟩
    rw [← ampLp_sub hg hv, ampLp_norm (amplitude_sub hg hv), ← weightAmp_sub]
    exact hNorm
  have hZero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  intro t ht
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hDeriv s hs).choose_spec.1.differentiableAt)
    (fun s hs => by
      rw [(hDeriv s hs).choose_spec.1.deriv]
      exact (hDeriv s hs).choose_spec.2)
    (convex_Icc (-1 : ℝ) 1) hZero ht
  have hT : ‖t - 0‖ ≤ 1 := by
    simpa only [sub_zero, Real.norm_eq_abs] using (abs_le.mpr ht)
  have hBound := hMean.trans (mul_le_of_le_one_right (mul_nonneg hL.le hD) hT)
  have hScaled (s : ℝ) : ampLp (weightAmp w (L • f s)) = L • ampLp (weightAmp w (f s)) := by
    rw [weightAmp_real_smul, ampLp_real_smul (hw s)]
  have hDiff : F t - F 0 = L • ampLp (weightAmp w (f t - f 0 - (t/L) • v)) := by
    simp only [F, hScaled, zero_smul, sub_zero]
    rw [weightAmp_sub, weightAmp_sub, weightAmp_real_smul,
      ampLp_sub (amplitude_sub (hw t) (hw 0)) (line_valid hv _), ampLp_sub (hw t) (hw 0),
      ampLp_real_smul hv, smul_sub, smul_sub, smul_smul,
      show L*(t/L) = t by field_simp]
    abel
  have hErr : Amplitude (weightAmp w (f t - f 0 - (t/L) • v)) := by
    rw [weightAmp_sub, weightAmp_sub, weightAmp_real_smul]
    exact amplitude_sub (amplitude_sub (hw t) (hw 0)) (line_valid hv _)
  rw [hDiff, norm_smul, Real.norm_of_nonneg hL.le, ampLp_norm hErr] at hBound
  exact le_of_mul_le_mul_left hBound hL

theorem broad_middle_smul {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (I : Finset ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp}
    (hf : Amplitude f) (b : ℝ) :
    middleSpeed C w I hL (line_valid hf b) =ᵐ[volume] b^2 • middleSpeed C w I hL hf := by
  have hL₀ := zero_lt_one.trans_le hL
  let X := dilate L (L • f)
  let Y := dilate L (L • (b • f))
  have hX : Amplitude X := dilate_valid hL₀ (line_valid hf L)
  have hY : Amplitude Y := dilate_valid hL₀ (line_valid (line_valid hf b) L)
  have hScale : Y = b • X := by
    dsimp only [X, Y]
    rw [smul_comm L b, dilate_real_smul]
  have hLab (i : ℕ) {g : Amp} (hg : Amplitude g) (he : g = b • X) :
      idealColourVelocity completedSectors c (newtonCubicBlock C w i) hg =ᵐ[volume]
        b^2 • idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX := by
    subst g
    exact idealColourVelocity_real_smul completedSectors c (newtonCubicBlock C w i) hX b
  have hShell (i : ℕ) : newtonCubicVelocity C w i hL (line_valid hf b) =ᵐ[volume]
      b^2 • newtonCubicVelocity C w i hL hf := by
    have he := dilate_congr_amp (inv_pos.mpr hL₀) (hLab i hY hScale)
    rw [dilate_real_smul] at he
    exact he
  filter_upwards [(Finset.eventually_all I).mpr fun i _ => hShell i] with k hk
  simp only [middleSpeed, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl (fun i hi => hk i hi)

end QG.Scalar.Dynamics.Radiation
