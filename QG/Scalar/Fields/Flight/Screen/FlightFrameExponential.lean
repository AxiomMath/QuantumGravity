import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Dynamics.Einstein.MarkedWords.ScreenTangent
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentControl
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The exponential of a bounded infinitesimal symplectic map on the screen. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open QG.Scalar.Dynamics.Einstein (screenTangent screenTangent_direct_amplitude
  screenTangent_inverse_amplitude screenTangent_direct_point screenTangent_inverse_point)

set_option autoImplicit false
set_option maxHeartbeats 750000

local instance flightFrameTopology : IsTopologicalRing (amplitudeSpace →L[ℝ] amplitudeSpace) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    ContinuousLinearMap.toSeminormedRing.toNonUnitalSeminormedRing

private def frameExponentialEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) : E ≃L[ℝ] E := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hRight : NormedSpace.exp B * NormedSpace.exp (-B) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl B).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hLeft : NormedSpace.exp (-B) * NormedSpace.exp B = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl B).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  exact ContinuousLinearEquiv.equivOfInverse' (NormedSpace.exp B) (NormedSpace.exp (-B)) hRight hLeft

private theorem frameExponential_norm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (hOne : ‖(1 : A)‖ ≤ 1) (B : A) :
    ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖ := by
  let term (n : ℕ) := (n.factorial : ℝ)⁻¹ • B ^ n
  let bound (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹ * ‖B‖ ^ n
  have hSeries : HasSum term (NormedSpace.exp B) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hBound : HasSum bound (Real.exp ‖B‖) := by
    simpa only [bound, smul_eq_mul, Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖B‖)
  have hDom (n : ℕ) : ‖term n‖ ≤ bound n := by
    refine (norm_smul_le _ _).trans ?_
    dsimp only [bound]
    rw [norm_inv, Real.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases n with
    | zero => simpa only [pow_zero] using hOne
    | succ n => exact norm_pow_le' B (Nat.succ_pos n)
  have hAbs := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) B
  calc
    _ = ‖∑' n, term n‖ := congrArg norm hSeries.tsum_eq.symm
    _ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' n, bound n := hAbs.tsum_le_tsum hDom hBound.summable
    _ = _ := hBound.tsum_eq

private theorem frameExponential_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (w : E) :
    ∃ f : ℝ → E, f 0 = w ∧ f 1 = frameExponentialEquiv B w ∧
      ∀ s : ℝ, HasDerivAt f (B (f s)) s := by
  refine ⟨fun s : ℝ => NormedSpace.exp (s • B) w, ?_, ?_, ?_⟩
  · simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  · change NormedSpace.exp ((1 : ℝ) • B) w = NormedSpace.exp B w
    rw [one_smul]
  · intro s
    exact (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s)

theorem flight_frame_exponential (B : amplitudeSpace →L[ℝ] amplitudeSpace)
    (hB : ∀ u v, (⟪u,B v⟫_ℂ).im = (⟪v,B u⟫_ℂ).im) :
    ∃ T : ScalarModel.Tangent, ∀ {f : Amp} (hf : Amplitude f),
      (∃ h : Amplitude (T.direct f),
        amplitudePoint h = (NormedSpace.exp B) (amplitudePoint hf)) ∧
      (∃ h : Amplitude (T.inverse f),
        amplitudePoint h = (NormedSpace.exp (-B)) (amplitudePoint hf)) ∧
      normAmp (T.direct f) ≤ Real.exp ‖B‖ * normAmp f ∧
      normAmp (T.inverse f) ≤ Real.exp ‖B‖ * normAmp f := by
  let U := frameExponentialEquiv B
  have hSymplectic (u v : amplitudeSpace) : (⟪U u, U v⟫_ℂ).im = (⟪u, v⟫_ℂ).im := by
    apply QG.Scalar.Dynamics.Radiation.broad_tangent_symplectic (A := fun _ => B) (t := 1) (T := U) _ _
    · intro w
      obtain ⟨f, hzero, hone, hDeriv⟩ := frameExponential_path B w
      exact ⟨f, hzero, hone, fun s _ => hDeriv s⟩
    · exact fun _ _ => hB
  refine ⟨screenTangent U hSymplectic, fun {f} hf => ?_⟩
  have hd := screenTangent_direct_amplitude U hSymplectic f
  have hi := screenTangent_inverse_amplitude U hSymplectic f
  have hdPoint : amplitudePoint hd = NormedSpace.exp B (amplitudePoint hf) :=
    screenTangent_direct_point U hSymplectic hf
  have hiPoint : amplitudePoint hi = NormedSpace.exp (-B) (amplitudePoint hf) :=
    screenTangent_inverse_point U hSymplectic hf
  refine ⟨⟨hd, hdPoint⟩, ⟨hi, hiPoint⟩, ?_, ?_⟩
  · have hInput : ‖amplitudePoint hf‖ = normAmp f := ampLp_norm hf
    have hOutput : ‖amplitudePoint hd‖ = normAmp ((screenTangent U hSymplectic).direct f) :=
      ampLp_norm hd
    rw [← hOutput, ← hInput, hdPoint]
    exact ((NormedSpace.exp B).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (frameExponential_norm (by exact ContinuousLinearMap.norm_id_le) B) (norm_nonneg _))
  have hInput : ‖amplitudePoint hf‖ = normAmp f := ampLp_norm hf
  have hOutput : ‖amplitudePoint hi‖ = normAmp ((screenTangent U hSymplectic).inverse f) :=
    ampLp_norm hi
  rw [← hOutput, ← hInput, hiPoint]
  have hNorm := frameExponential_norm (by exact ContinuousLinearMap.norm_id_le) (-B)
  rw [ContinuousLinearMap.opNorm_neg] at hNorm
  exact ((NormedSpace.exp (-B)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

end QG.Scalar.Fields
