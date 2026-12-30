import QG.Scalar.Fields.Flight.Time.FlightFrameRestore
import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-! Recover the complex reflected pairing from its two real tests. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1500000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_time_match {W : FrameOp}
    (hw : ∀ a b, (⟪W a,W b⟫_ℂ).im = (⟪a,b⟫_ℂ).im)
    {z u : amplitudeSpace} {v : RealFrameAmbient} {η ε : ℝ}
    {A : amplitudeSpace →L[ℝ] RealFrameAmbient} (hA : ‖A‖ ≤ 1)
    (hv : ‖v - (W z).val‖ ≤ η)
    (hu : ‖A (W u) - (W u).val‖ ≤ ε)
    (hi : ‖A (W (Complex.I • u)) - (W (Complex.I • u)).val‖ ≤ ε) :
    let f : amplitudeSpace →L[ℝ] ℝ :=
      Complex.imCLM.comp (((innerSL ℂ v).restrictScalars ℝ).comp (A.comp W))
    ‖StrongDual.extendRCLike (𝕜 := ℂ) f u + Complex.I * ⟪z,u⟫_ℂ‖ ≤
      2 * (η * (‖W‖ * ‖u‖) + ‖W z‖ * ε) := by
  intro f
  have hη : 0 ≤ η := (norm_nonneg _).trans hv
  have hTest (a : amplitudeSpace) (ha : ‖A (W a) - (W a).val‖ ≤ ε) :
      |f a - (⟪z,a⟫_ℂ).im| ≤ η * (‖W‖ * ‖a‖) + ‖W z‖ * ε := by
    have hContract : ‖A (W a)‖ ≤ ‖W‖ * ‖a‖ := calc
      _ ≤ ‖A‖ * ‖W a‖ := A.le_opNorm _
      _ ≤ ‖W a‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg (W a))
      _ ≤ _ := W.le_opNorm _
    have hSplit : ⟪v,A (W a)⟫_ℂ - ⟪(W z).val,(W a).val⟫_ℂ =
        ⟪v - (W z).val,A (W a)⟫_ℂ + ⟪(W z).val,A (W a) - (W a).val⟫_ℂ := by
      rw [inner_sub_left (𝕜 := ℂ) v (W z).val (A (W a)),
        inner_sub_right (𝕜 := ℂ) (W z).val (A (W a)) (W a).val, sub_add_sub_cancel]
    have hIm : f a - (⟪z,a⟫_ℂ).im =
        (⟪v,A (W a)⟫_ℂ - ⟪(W z).val,(W a).val⟫_ℂ).im := by
      change (⟪v,A (W a)⟫_ℂ).im - (⟪z,a⟫_ℂ).im = _
      rw [Complex.sub_im, ← hw z a, Submodule.coe_inner amplitudeSpace (W z) (W a)]
    rw [hIm, hSplit]
    refine (Complex.abs_im_le_norm _).trans ?_
    calc
      _ ≤ ‖⟪v - (W z).val,A (W a)⟫_ℂ‖ + ‖⟪(W z).val,A (W a) - (W a).val⟫_ℂ‖ :=
        norm_add_le _ _
      _ ≤ ‖v - (W z).val‖ * ‖A (W a)‖ + ‖(W z).val‖ * ‖A (W a) - (W a).val‖ :=
        add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _)
      _ ≤ _ := add_le_add (mul_le_mul hv hContract (norm_nonneg _) hη)
        (mul_le_mul_of_nonneg_left ha (norm_nonneg (W z).val))
  let e : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) f u + Complex.I * ⟪z,u⟫_ℂ
  have hReF : (StrongDual.extendRCLike (𝕜 := ℂ) f u).re = f u :=
    StrongDual.re_extendRCLike_apply (𝕜 := ℂ) f u
  have hImF : (StrongDual.extendRCLike (𝕜 := ℂ) f u).im = -f (Complex.I • u) :=
    StrongDual.im_extendRCLike_apply (𝕜 := ℂ) f u
  have hRe : e.re = f u - (⟪z,u⟫_ℂ).im := by
    dsimp only [e]
    rw [Complex.add_re, Complex.I_mul_re, hReF, sub_eq_add_neg]
  have hRotPair : (⟪z,Complex.I • u⟫_ℂ).im = (⟪z,u⟫_ℂ).re := by
    rw [inner_smul_right (𝕜 := ℂ) z u Complex.I, Complex.I_mul_im]
  have hIm : e.im = (⟪z,Complex.I • u⟫_ℂ).im - f (Complex.I • u) := by
    dsimp only [e]
    rw [Complex.add_im, Complex.I_mul_im, hImF, hRotPair, sub_eq_add_neg, add_comm]
  have hRotNorm : ‖Complex.I • u‖ = ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hRot := hTest (Complex.I • u) hi
  rw [hRotNorm] at hRot
  calc
    ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
    _ = |f u - (⟪z,u⟫_ℂ).im| + |f (Complex.I • u) - (⟪z,Complex.I • u⟫_ℂ).im| := by
      rw [hRe, hIm, abs_sub_comm (⟪z,Complex.I • u⟫_ℂ).im]
    _ ≤ (η * (‖W‖ * ‖u‖) + ‖W z‖ * ε) + (η * (‖W‖ * ‖u‖) + ‖W z‖ * ε) :=
      add_le_add (hTest u hu) hRot
    _ = _ := by rw [← two_mul]

end QG.Scalar.Fields
