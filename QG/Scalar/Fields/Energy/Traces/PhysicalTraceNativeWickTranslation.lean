import QG.Boson.Invariance
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledShear
import QG.Scalar.Geometry.CalibrationNative.NativePairCoherent

/-! The deterministic Wick velocity commutes with spatial translations. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private space_congr space_smul from QG.Boson.WhiteActions
open private ofAmp ofAmp_rep from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
open private wickShift wickConfiguration wickRiesz from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalWickShear
open private riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private translate_eq_spaceAmp dilate_translate_native from QG.Scalar.Geometry.CalibrationNative.NativePairCoherent

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem wickNative_dilation_space {L : ℝ} (hL : 0 < L) (x : Space3)
    (u : realFrameSpace) :
    dilationFrame hL (spaceFrame x u) = spaceFrame (L • x) (dilationFrame hL u) := by
  apply Subtype.ext
  apply frameRep_ext
  exact (dilationFrame_rep hL _).trans
    ((dilate_congr_amp hL (spaceFrame_rep x u)).trans
      ((EventuallyEq.of_eq (by simpa only [translate_eq_spaceAmp] using
        dilate_translate_native L x (frameRep u))).trans
        ((space_congr (L • x) (dilationFrame_rep hL u).symm).trans
          (spaceFrame_rep (L • x) (dilationFrame hL u)).symm)))

/-- The original centered quadratic Wick form transforms both white-frame
slots together with the deterministic amplitude. -/
theorem physicalTrace_nativeWickForm_translate {c : Constants} (A : Shear c)
    {L : ℝ} (hL : 0 < L) (strength : ℝ) {f : Amp} (hf : Amplitude f) (x : Space3)
    (u v : realFrameSpace) :
    (signedFreeNativeWickForm A hL strength (spaceAmp x f)).B (spaceFrame x u) (spaceFrame x v) =
      (signedFreeNativeWickForm A hL strength f).B u v := by
  change 3 * A.A (shift (dilate L ((strength : ℂ) • spaceAmp x f)))
    (dilationFrame hL (spaceFrame x u)) (dilationFrame hL (spaceFrame x v)) =
      3 * A.A (shift (dilate L ((strength : ℂ) • f))) (dilationFrame hL u) (dilationFrame hL v)
  have hSpace : dilate L ((strength : ℂ) • spaceAmp x f) =
      spaceAmp (L • x) (dilate L ((strength : ℂ) • f)) := by
    rw [← space_smul, ← translate_eq_spaceAmp, dilate_translate_native, translate_eq_spaceAmp]
  rw [hSpace, shift_space (L • x) (dilate_valid hL (amplitude_smul _ hf)),
    wickNative_dilation_space, wickNative_dilation_space]
  congr 1
  let O := spaceFrame (L • x)
  let d := shift (dilate L ((strength : ℂ) • f))
  let p := dilationFrame hL u
  let q := dilationFrame hL v
  have h₀ := A.space_invariant (L • x) d (p + q)
  have h₁ := A.space_invariant (L • x) d p
  have h₂ := A.space_invariant (L • x) d q
  change A.A (O d) (O (p + q)) (O (p + q)) = A.A d (p + q) (p + q) at h₀
  change A.A (O d) (O p) (O p) = A.A d p p at h₁
  change A.A (O d) (O q) (O q) = A.A d q q at h₂
  simp only [map_add, add_apply] at h₀
  rw [A.swap₂ (O d) (O q) (O p), A.swap₂ d q p] at h₀
  change A.A (O d) (O p) (O q) = A.A d p q
  linarith only [h₀, h₁, h₂]


private def nativeScreenTranslate (x : Space3) (u : screenSpace) : screenSpace :=
  ofAmp (spaceAmp x (frameRep u)) (space_valid x (screen_valid u))

private theorem nativeScreenTranslate_rep (x : Space3) (u : screenSpace) :
    frameRep (nativeScreenTranslate x u) =ᵐ[volume] spaceAmp x (frameRep u) :=
  ofAmp_rep _ _

private theorem nativeScreenTranslate_norm (x : Space3) (u : screenSpace) :
    ‖nativeScreenTranslate x u‖ = ‖u‖ := by
  change ‖ampLp (spaceAmp x (frameRep u))‖ = ‖(u : RealFrameAmbient)‖
  calc
    _ = normAmp (spaceAmp x (frameRep u)) := ampLp_norm (space_valid x (screen_valid u))
    _ = normAmp (frameRep u) := by unfold normAmp; rw [space_pair]
    _ = _ := (ampLp_norm (screen_valid u)).symm.trans (congrArg norm (screen_rep u))

private theorem nativeScreenTranslate_cancel (x : Space3) (u : screenSpace) :
    nativeScreenTranslate x (nativeScreenTranslate (-x) u) = u := by
  apply Subtype.ext
  apply frameRep_ext
  refine (nativeScreenTranslate_rep x _).trans ?_
  refine (space_congr x (nativeScreenTranslate_rep (-x) u)).trans ?_
  rw [space_inverse]

/-- The original Fourier translation is a real unitary on the unweighted
screened amplitude space that carries the white slots. -/
def physicalTraceNativeScreenTranslate (x : Space3) : screenSpace ≃ₗᵢ[ℝ] screenSpace :=
  LinearIsometryEquiv.ofBounds {
    toFun := nativeScreenTranslate x
    invFun := nativeScreenTranslate (-x)
    left_inv := fun u => by simpa only [neg_neg] using nativeScreenTranslate_cancel (-x) u
    right_inv := nativeScreenTranslate_cancel x
    map_add' := fun u v => by
      apply Subtype.ext
      apply frameRep_ext
      refine (nativeScreenTranslate_rep x (u + v)).trans ?_
      apply (space_congr x (frameRep_add (u : RealFrameAmbient) v)).trans
      rw [space_add]
      exact ((nativeScreenTranslate_rep x u).add (nativeScreenTranslate_rep x v)).symm.trans
        (frameRep_add (nativeScreenTranslate x u : RealFrameAmbient) (nativeScreenTranslate x v)).symm
    map_smul' := fun t u => by
      apply Subtype.ext
      apply frameRep_ext
      refine (nativeScreenTranslate_rep x (t • u)).trans ?_
      apply (space_congr x (frameRep_smul (t : ℂ) (u : RealFrameAmbient))).trans
      rw [space_smul]
      exact ((nativeScreenTranslate_rep x u).const_smul (t : ℂ)).symm.trans
        (frameRep_smul (t : ℂ) (nativeScreenTranslate x u : RealFrameAmbient)).symm
  } (fun u => (nativeScreenTranslate_norm x u).le) (fun u => (nativeScreenTranslate_norm (-x) u).le)

theorem physicalTrace_nativeScreenTranslate_rep (x : Space3) (u : screenSpace) :
    frameRep (physicalTraceNativeScreenTranslate x u) =ᵐ[volume] spaceAmp x (frameRep u) :=
  nativeScreenTranslate_rep x u

private theorem nativeWickShift_translate (x : Space3) (u : screenSpace) :
    wickShift (physicalTraceNativeScreenTranslate x u) = spaceFrame x (wickShift u) := by
  change shift (frameRep (physicalTraceNativeScreenTranslate x u)) = spaceFrame x (shift (frameRep u))
  rw [← shift_space x (screen_valid u)]
  exact shift_congr (screen_valid _) (space_valid x (screen_valid u))
    (physicalTrace_nativeScreenTranslate_rep x u)

private theorem nativeWickConfiguration_translate (x : Space3) (u : realFrameSpace) :
    wickConfiguration (spaceFrame x u) = physicalTraceNativeScreenTranslate x (wickConfiguration u) := by
  apply Subtype.ext
  apply frameRep_ext
  refine (ofAmp_rep _ (config_valid _)).trans ((config_space x u).trans ?_)
  refine (space_congr x (ofAmp_rep _ (config_valid u))).symm.trans ?_
  exact (physicalTrace_nativeScreenTranslate_rep x (wickConfiguration u)).symm

/-- Fourier translation intertwines the two centered screened Wick velocities
on every white slot, including after the original signed scalar scaling. -/
theorem physicalTrace_nativeWickShear_translate {c : Constants} (A : Shear c)
    {L : ℝ} (hL : 0 < L) (strength t : ℝ) {f : Amp} (hf : Amplitude f) (x : Space3)
    (u : screenSpace) :
    (t • physicalWickShear (signedFreeNativeWickForm A hL strength (spaceAmp x f)))
        (physicalTraceNativeScreenTranslate x u) =
      physicalTraceNativeScreenTranslate x
        ((t • physicalWickShear (signedFreeNativeWickForm A hL strength f)) u) := by
  let P := signedFreeNativeWickForm A hL strength f
  let P' := signedFreeNativeWickForm A hL strength (spaceAmp x f)
  let u₀ := wickShift u
  have hw : wickRiesz (P'.B (spaceFrame x u₀)) = spaceFrame x (wickRiesz (P.B u₀)) := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨w, rfl⟩ := (spaceFrame x).surjective v
    change ⟪wickRiesz (P'.B (spaceFrame x u₀)), spaceFrame x w⟫_ℝ =
      ⟪spaceFrame x (wickRiesz (P.B u₀)), spaceFrame x w⟫_ℝ
    calc
      _ = P'.B (spaceFrame x u₀) (spaceFrame x w) := riesz_apply _ _
      _ = P.B u₀ w := physicalTrace_nativeWickForm_translate A hL strength hf x u₀ w
      _ = ⟪wickRiesz (P.B u₀), w⟫_ℝ := (riesz_apply _ _).symm
      _ = _ := ((spaceFrame x).inner_map_map _ _).symm
  change (t • physicalWickShear P') (physicalTraceNativeScreenTranslate x u) =
    physicalTraceNativeScreenTranslate x ((t • physicalWickShear P) u)
  simp only [physicalWickShear, smul_apply, comp_apply, map_smul, nativeWickShift_translate]
  rw [hw, nativeWickConfiguration_translate]

end QG.Scalar.Fields
