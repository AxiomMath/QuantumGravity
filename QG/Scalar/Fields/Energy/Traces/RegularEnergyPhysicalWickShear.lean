import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
import QG.Scalar.Fields.Transfers.MovingWickCovariance

/-! The actual quadratic Wick velocity on the real screened amplitude space. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private ofAmp ofAmp_rep from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
open private riesz riesz_apply riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

private theorem wickShift_congr {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : f =ᵐ[volume] g) : shift f = shift g := by
  apply ext_inner_left ℝ
  intro v
  rw [shift_inner v hf, shift_inner v hg, realFrame_pair_congr EventuallyEq.rfl h]

private def wickShift : screenSpace →L[ℝ] realFrameSpace :=
  LinearMap.mkContinuous {
    toFun := fun x => shift (frameRep x)
    map_add' := fun x y => by
      exact (wickShift_congr (screen_valid (x + y)) (amplitude_add (screen_valid x) (screen_valid y))
        (frameRep_add (x : RealFrameAmbient) (y : RealFrameAmbient))).trans
        (shift_add (screen_valid x) (screen_valid y))
    map_smul' := fun t x => by
      exact (wickShift_congr (screen_valid (t • x)) (amplitude_smul (t : ℂ) (screen_valid x))
        (frameRep_smul (t : ℂ) (x : RealFrameAmbient))).trans (shift_smul t (screen_valid x))
  } 2 (fun x => by
    change ‖shift (frameRep x)‖ ≤ 2 * ‖(x : RealFrameAmbient)‖
    simpa only [← ampLp_norm (screen_valid x), screen_rep] using shift_bound (screen_valid x))

private def wickConfiguration : realFrameSpace →L[ℝ] screenSpace :=
  LinearMap.mkContinuous {
    toFun := fun x => ofAmp (configuration x) (config_valid x)
    map_add' := fun x y => Subtype.ext (by
      change ampLp (configuration (x + y)) = ampLp (configuration x) + ampLp (configuration y)
      rw [ampLp_congr (config_valid _) (amplitude_add (config_valid x) (config_valid y))
        (config_add x y), ampLp_add (config_valid x) (config_valid y)])
    map_smul' := fun t x => Subtype.ext (by
      change ampLp (configuration (t • x)) = (t : ℂ) • ampLp (configuration x)
      rw [ampLp_congr (config_valid _) (amplitude_smul _ (config_valid x)) (config_smul t x),
        ampLp_smul _ (config_valid x)])
  } 1 (fun x => by
    change ‖ampLp (configuration x)‖ ≤ _
    have hd := config_isometry.dist_eq x 0
    rw [ampLp_congr (config_valid 0) zero_amplitude config_zero, ampLp_zero,
      dist_zero_right, dist_zero_right] at hd
    simpa only [one_mul] using hd.le)

private def wickRiesz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The ordinary amplitude velocity determined by the centered quadratic
Wick form, with the original sign of its Stone action. -/
def physicalWickShear (P : WickForm) : screenSpace →L[ℝ] screenSpace :=
  (-2 : ℝ) • wickConfiguration.comp (wickRiesz.comp (P.B.comp wickShift))

theorem physicalWickShear_rep (P : WickForm) (x : screenSpace) :
    frameRep (physicalWickShear P x) =ᵐ[volume] P.quadraticVelocity (frameRep x) := by
  let q := riesz (P.B (shift (frameRep x)))
  have h : (P.quadraticPart.translated (shift (frameRep x))).drift 1 = (-2 : ℝ) • q := by
    let v := shift (frameRep x)
    have hL : (P.quadraticPart.translated v).L = (2 : ℝ) • P.B v := by
      simp [WickForm.quadraticPart, WickForm.translated]
    rw [WickForm.drift, hL, riesz_smul, smul_smul]
    change (-(1 : ℝ) * 2) • q = (-2 : ℝ) • q
    rw [show -(1 : ℝ) * 2 = -2 by norm_num]
  unfold WickForm.quadraticVelocity
  rw [h]
  have he : physicalWickShear P x = wickConfiguration ((-2 : ℝ) • q) := by
    rw [map_smul]
    rfl
  rw [he]
  exact ofAmp_rep (configuration _) (config_valid _)

private theorem physicalWickShear_pair_right (P : WickForm) (x y : screenSpace) :
    (pairAmp (frameRep x) (frameRep (physicalWickShear P y))).im =
      P.B (shift (frameRep y)) (shift (frameRep x)) := by
  let q := riesz (P.B (shift (frameRep y)))
  have he : physicalWickShear P y = wickConfiguration ((-2 : ℝ) • q) := by
    rw [map_smul]
    rfl
  have hr : frameRep (physicalWickShear P y) =ᵐ[volume] configuration ((-2 : ℝ) • q) := by
    rw [he]
    exact ofAmp_rep (configuration _) (config_valid _)
  rw [realFrame_pair_congr EventuallyEq.rfl hr, ← pair_conj (configuration _) (frameRep x),
    Complex.conj_im]
  have hs := shift_inner ((-2 : ℝ) • q) (screen_valid x)
  have he' : ⟪(-2 : ℝ) • q, shift (frameRep x)⟫_ℝ =
      -2 * P.B (shift (frameRep y)) (shift (frameRep x)) :=
    (real_inner_smul_left q _ (-2 : ℝ)).trans (congrArg ((-2 : ℝ) * ·) (riesz_apply _ _))
  linarith only [hs, he']

/-- Symmetry of the installed Wick form gives infinitesimal symplecticity
in the physical Fourier pairing on the entire screened label space. -/
theorem physicalWickShear_symplectic (P : WickForm) (x y : screenSpace) :
    (pairAmp (frameRep (physicalWickShear P x)) (frameRep y)).im +
      (pairAmp (frameRep x) (frameRep (physicalWickShear P y))).im = 0 := by
  rw [← pair_conj (frameRep y) (frameRep (physicalWickShear P x)), Complex.conj_im,
    physicalWickShear_pair_right, physicalWickShear_pair_right, P.symm (shift (frameRep y)),
    neg_add_cancel]

end QG.Scalar.Fields
