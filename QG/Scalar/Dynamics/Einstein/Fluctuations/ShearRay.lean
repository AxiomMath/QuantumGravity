import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticAnnularLabel
import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticTransport
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Integration.Propagation.RegisteredChargeShearRay

/-! The exact comoving centre along an affine amplitude ray. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private riesz riesz_apply riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private dilate_add_amp dilate_congr_amp dilate_smul_amp
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private pullback_translated_drift from QG.Scalar.Fields.Probes.Moments.ResponseQuadraticAnnularLabel
open private wickDrift_ray from QG.Scalar.Integration.Propagation.RegisteredChargeShearRay

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem wickDrift_cross {c : Constants} (A : Shear c)
    (u v : realFrameSpace) (τ : ℝ) :
    (A.form (u + v)).drift τ - (A.form u).drift τ - (A.form v).drift τ =
      ((A.form u).quadraticPart.translated v).drift τ := by
  apply ext_inner_right ℝ
  intro z
  have hDrift (P : WickForm) : ⟪P.drift τ, z⟫_ℝ = -τ * P.L z :=
    (real_inner_smul_left _ _ _).trans (congrArg (-τ * ·) (riesz_apply _ z))
  simp only [inner_sub_left, hDrift, A.form_L, WickForm.translated, WickForm.quadraticPart,
    zero_add, smul_apply, smul_eq_mul, A.form_B, map_add, add_apply]
  rw [A.swap₁ v u z]
  ring

/-- The exact comoving centre has the residual quadratic shear label as its
linear coefficient along every valid real amplitude ray. -/
theorem large_kick_centre_ray {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (t : ℝ) :
    let C := responseLargeKickCenterLabel A hL
    let P := responseLargeKickQuadratic A hL f
    C (f + t • g) =ᵐ[volume]
      C f + t • P.quadraticShearLabel (-1 / c.hbar) g + t ^ 2 • (C g - g) := by
  intro C P
  let τ := -1 / c.hbar
  let U := dilationFrame hL
  let input (a : Amp) := dilate L (L • a)
  let u := shift (input f)
  let v := shift (input g)
  let D (x : realFrameSpace) := (A.form x).drift τ
  let d (a : Amp) := U.symm (D (shift (input a)))
  let Q := (A.form u).quadraticPart
  let q := (P.translated (shift g)).drift τ
  have hInput : input (f + t • g) = input f + t • input g := by
    change dilate L ((L : ℂ) • (f + (t : ℂ) • g)) =
      dilate L ((L : ℂ) • f) + (t : ℂ) • dilate L ((L : ℂ) • g)
    simp only [smul_add, dilate_add_amp, dilate_smul_amp, smul_comm (L : ℂ) (t : ℂ)]
  have hfInput : Amplitude (input f) := dilate_valid hL (line_valid hf L)
  have hgInput : Amplitude (input g) := dilate_valid hL (line_valid hg L)
  have hShift : shift (input (f + t • g)) = u + t • v := by
    rw [hInput, shift_add hfInput (line_valid hgInput t)]
    exact congrArg (u + ·) (shift_smul t hgInput)
  have hDilate : U (shift g) = shift (dilate L g) := by
    apply Subtype.ext
    apply frameRep_ext
    exact (dilationFrame_rep hL (shift g)).trans
      ((dilate_congr_amp hL (shift_rep hg)).trans
        ((EventuallyEq.of_eq (shiftAmp_dilate L g).symm).trans
          (shift_rep (dilate_valid hL hg)).symm))
  have hDirection : v = L • U (shift g) := by
    change shift (dilate L ((L : ℂ) • g)) = _
    rw [dilate_smul_amp, shift_smul L (dilate_valid hL hg), hDilate]
  have hLinear : U.symm (D (u + v) - D u - D v) = L • q := by
    change U.symm (D (u + v) - D u - D v) = L • ((Q.pullback U).translated (shift g)).drift τ
    rw [show D (u + v) - D u - D v = (Q.translated v).drift τ from wickDrift_cross A u v τ,
      pullback_translated_drift, ← U.symm.map_smul, hDirection]
    have hLcoeff : (Q.translated (L • U (shift g))).L =
        L • (Q.translated (U (shift g))).L := by
      change (0 : WhiteLinear) + (2 : ℝ) • Q.B (L • U (shift g)) =
        L • (0 + (2 : ℝ) • Q.B (U (shift g)))
      simp only [zero_add, map_smul, smul_comm (2 : ℝ) L]
    have hRiesz : riesz (Q.translated (L • U (shift g))).L =
        L • riesz (Q.translated (U (shift g))).L :=
      (congrArg (@riesz realFrameSpace _ _ _) hLcoeff).trans
        (riesz_smul ((Q.translated (U (shift g))).L : realFrameSpace →L[ℝ] ℝ) L)
    exact congrArg U.symm ((congrArg ((-τ) • ·) hRiesz).trans (smul_comm (-τ) L _))
  have hDrift : d (f + t • g) = d f + t • (L • q) + t ^ 2 • d g := by
    change U.symm (D (shift (input (f + t • g)))) = _
    have hRay : D (u + t • v) = D u + t • (D (u + v) - D u - D v) + t ^ 2 • D v :=
      wickDrift_ray A u v t
    rw [hShift, hRay, map_add, map_add, map_smul, map_smul, hLinear]
  let K (x : realFrameSpace) := (L⁻¹ : ℂ) • configuration x
  have hKAdd (x y : realFrameSpace) : K (x + y) =ᵐ[volume] K x + K y := by
    simpa only [K, smul_add] using (config_add x y).const_smul (L⁻¹ : ℂ)
  have hKSmul (r : ℝ) (x : realFrameSpace) : K (r • x) =ᵐ[volume] r • K x := by
    change K (r • x) =ᵐ[volume] (r : ℂ) • K x
    simpa only [K, smul_comm (L⁻¹ : ℂ) (r : ℂ)] using (config_smul r x).const_smul (L⁻¹ : ℂ)
  have hKCancel : K (L • q) =ᵐ[volume] configuration q := by
    refine (hKSmul L q).trans (EventuallyEq.of_eq ?_)
    change (L : ℂ) • (L⁻¹ : ℂ) • configuration q = _
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_smul]
  have hConfig : K (d (f + t • g)) =ᵐ[volume] K (d f) + t • configuration q + t ^ 2 • K (d g) := by
    rw [hDrift]
    have hT : K (t • (L • q)) =ᵐ[volume] t • configuration q :=
      (hKSmul t (L • q)).trans (hKCancel.const_smul (t : ℂ))
    exact (hKAdd _ _).trans
      (((hKAdd _ _).trans (EventuallyEq.rfl.add hT)).add (hKSmul (t ^ 2) (d g)))
  change f + t • g + K (d (f + t • g)) =ᵐ[volume]
    f + K (d f) + t • (g + configuration q) + t ^ 2 • (g + K (d g) - g)
  refine (EventuallyEq.rfl.add hConfig).trans (EventuallyEq.of_eq ?_)
  rw [add_sub_cancel_left, smul_add]
  abel

end QG.Scalar.Dynamics.Einstein
