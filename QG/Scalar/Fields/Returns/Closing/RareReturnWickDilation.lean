import QG.Scalar.Fields.Returns.Closing.RareReturnWickStone
import QG.Boson.Motion

/-! Dilation of the white frame and Wick multipliers on the completed carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Boson

open ScalarModel Recognition
open private frameAction unitary_displacement from QG.Boson.WhiteActions

private theorem dilate_add_amp (L : ℝ) (f g : Amp) :
    dilate L (f + g) = dilate L f + dilate L g := by
  funext k i
  simp [dilate, mul_add]

private theorem dilate_smul_amp (L : ℝ) (a : ℂ) (f : Amp) :
    dilate L (a • f) = a • dilate L f := by
  funext k i
  simp only [dilate, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dilate_congr_amp {L : ℝ} (hL : 0 < L) {f g : Amp} (h : f =ᵐ[volume] g) :
    dilate L f =ᵐ[volume] dilate L g := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae h]
    with k hk
  funext i
  simp only [dilate, hk]

private theorem dilate_mate_amp (L : ℝ) (f : Amp) :
    realMate (dilate L f) = dilate L (realMate f) := by
  funext k i
  simp [realMate, dilate, smul_neg]

private theorem dilate_real_amp {L : ℝ} (hL : 0 < L) {f : Amp} (hf : RealSection f) :
    RealSection (dilate L f) :=
  ⟨dilate_valid hL hf.1, (EventuallyEq.of_eq (dilate_mate_amp L f)).trans
    (dilate_congr_amp hL hf.2)⟩

/-- Dilation of real white sections with the unitary one-leg normalization. -/
def dilationFrame {L : ℝ} (hL : 0 < L) : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace :=
  frameAction (dilate L) (dilate L⁻¹)
    (dilate_real_amp hL) (dilate_real_amp (inv_pos.mpr hL))
    (dilate_congr_amp hL) (dilate_congr_amp (inv_pos.mpr hL))
    (fun f => by simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) f)
    (dilate_inverse hL) (dilate_add_amp L) (fun r => dilate_smul_amp L r)
    (fun f => dilate_pair hL f f)

theorem dilationFrame_rep {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    frameRep (dilationFrame hL u) =ᵐ[volume] dilate L (frameRep u) :=
  realFrameOfAmp_rep _ (dilate_real_amp hL (frameRep_real u))

private theorem dilate_undo (L : ℝ) (f : Amp) :
    undoScalar (dilate L f) = dilate L (undoScalar f) := by
  funext k i
  by_cases hi : i = sc <;> simp [undoScalar, dilate, hi, mul_left_comm]

theorem dilationFrame_configuration {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    configuration (dilationFrame hL u) =ᵐ[volume] dilate L (configuration u) :=
  (undo_congr (dilationFrame_rep hL u)).trans (EventuallyEq.of_eq (dilate_undo L (frameRep u)))

theorem Sectors.scaling_displacement {H : Hilbert} (S : Sectors H) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (v : H.E) :
    S.scaling L (S.displacement f v) = S.displacement (dilate L f) (S.scaling L v) :=
  unitary_displacement S _ _ (dilate_valid hL) (dilate_add_amp L) (dilate_pair hL)
    (fun {_} h => S.scalingLaw L hL _ h) hf v

theorem Sectors.scaling_M {H : Hilbert} (S : Sectors H) {L : ℝ} (hL : 0 < L)
    (u : realFrameSpace) (v : H.E) :
    S.scaling L (S.M u v) = S.M (dilationFrame hL u) (S.scaling L v) := by
  rw [Sectors.M, Sectors.M, S.scaling_displacement hL (config_valid u),
    S.displacement_congr (dilate_valid hL (config_valid u)) (config_valid _)
      (dilationFrame_configuration hL u).symm]

theorem Sectors.scaling_vac {H : Hilbert} (S : Sectors H) {L : ℝ} (hL : 0 < L) :
    S.scaling L S.vac = S.vac := by
  rw [Sectors.vac, S.scalingLaw L hL 0 zero_amplitude]
  exact congrArg S.expVec (by funext k i; simp [dilate])

/-- Compare the Wick actions when their coefficients agree after dilation
in each of the real white arguments. -/
theorem WickForm.action_dilation {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (P Q : WickForm)
    (hB : ∀ u v, P.B u v = Q.B (dilationFrame hL u) (dilationFrame hL v))
    (hLin : ∀ u, P.L u = Q.L (dilationFrame hL u)) (hr : P.r = Q.r)
    (t : ℝ) (v : H.E) :
    S.scaling L (P.action S B t v) = Q.action S B t (S.scaling L v) := by
  refine P.action_unitary S B B Q (dilationFrame hL) (S.scaling L) (S.scaling_vac hL)
    (S.scaling_M hL) ?_ t v
  intro u
  simp only [WickForm.fourier, gaussFactor, LinearIsometryEquiv.norm_map, hr, hLin, hB]

end QG.Boson
