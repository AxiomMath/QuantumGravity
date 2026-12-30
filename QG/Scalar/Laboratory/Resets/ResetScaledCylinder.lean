import QG.Scalar.Laboratory.Paths.PathGaugeSplit
import QG.Scalar.Laboratory.Resets.ResetComovingTrilinear
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraphTransport

/-! A physical dilation carries the white basis and its entire finite
cylinder calculus, including the projected reset phases. -/

noncomputable section
open Filter MeasureTheory Submodule Set
open scoped ComplexConjugate
namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition
open private frameAction frame_eq from QG.Boson.WhiteActions
open private scaling_displacement from QG.Scalar.Laboratory.Paths.PathGaugeSplit

private theorem resetDilate_congr {L : ℝ} (hL : 0 < L) {f g : Amp}
    (h : f =ᵐ[volume] g) : dilate L f =ᵐ[volume] dilate L g := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae h]
    with k hk
  funext j
  simp only [dilate, hk]

private theorem resetDilate_real {L : ℝ} (hL : 0 < L) {f : Amp} (hf : RealSection f) :
    RealSection (dilate L f) := by
  refine ⟨dilate_valid hL hf.1, ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hf.2]
    with k hk
  funext j
  change conj ((L ^ (3/2 : ℝ) : ℝ) * f (L • -k) j) =
    (L ^ (3/2 : ℝ) : ℝ) * f (L • k) j
  rw [smul_neg, map_mul, Complex.conj_ofReal]
  exact congrArg (fun z : ℂ => (L ^ (3/2 : ℝ) : ℝ) * z) (congrFun hk j)

/-- The physical positive dilation on the real one-particle Hilbert space. -/
def resetDilateIso {L : ℝ} (hL : 0 < L) : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace :=
  frameAction (dilate L) (dilate L⁻¹) (resetDilate_real hL) (resetDilate_real (inv_pos.2 hL))
    (resetDilate_congr hL) (resetDilate_congr (inv_pos.2 hL))
    (fun f => by simpa only [inv_inv] using dilate_inverse (inv_pos.2 hL) f)
    (dilate_inverse hL)
    (fun f g => by funext k j; simp [dilate, mul_add])
    (fun t f => by funext k j; simp [dilate, mul_left_comm])
    (fun f => dilate_pair hL f f)

theorem resetDilateIso_apply {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    resetDilateIso hL u = resetDilateReal hL u := rfl

private theorem resetDilate_rotateScalar (L : ℝ) (f : Amp) :
    rotateScalar (dilate L f) = dilate L (rotateScalar f) := by
  funext k j
  by_cases hj : j = sc <;> simp [rotateScalar, signAmp, undoScalar, dilate, hj, mul_left_comm]

private theorem resetDilate_mate (L : ℝ) (f : Amp) :
    realMate (dilate L f) = dilate L (realMate f) := by
  funext k j
  simp [realMate, dilate, smul_neg]

theorem resetDilate_shift {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    shift (dilate L f) = resetDilateIso hL (shift f) := by
  apply frame_eq
  rw [resetDilateIso_apply]
  refine (shift_rep (dilate_valid hL hf)).trans (EventuallyEq.trans ?_
    ((resetDilateReal_rep hL (shift f)).trans
      (resetDilate_congr hL (shift_rep hf))).symm)
  apply EventuallyEq.of_eq
  rw [shiftAmp, resetDilate_rotateScalar, resetDilate_mate, shiftAmp]
  funext k j
  simp only [dilate, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

private theorem resetDilate_configuration {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    configuration (resetDilateIso hL u) =ᵐ[volume] dilate L (configuration u) := by
  rw [resetDilateIso_apply]
  apply (undo_congr (resetDilateReal_rep hL u)).trans
  apply EventuallyEq.of_eq
  funext k j
  by_cases hj : j = sc <;> simp [configuration, undoScalar, dilate, hj, mul_left_comm]

private theorem resetDilate_assemble {L : ℝ} (hL : 0 < L) {n : ℕ}
    (b : WhiteBasis) (a : Fin n → ℝ) :
    assemble (whiteBasisMove b (resetDilateIso hL)) a = resetDilateIso hL (assemble b a) := by
  simp only [Boson.assemble, map_sum, map_smul, whiteBasisMove_apply]

/-- Functional calculus in the dilated physical basis is conjugate by the
ordinary Fock dilation to the same polynomial in the comoving basis. -/
theorem resetDilate_cylinder {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    {L : ℝ} (hL : 0 < L) {n : ℕ} {p : (Fin n → ℝ) → ℝ} (hp : Measurable p) (t : ℝ)
    (v : H.E) :
    S.scaling L (S.cylinder b hp t v) =
      S.cylinder (whiteBasisMove b (resetDilateIso hL)) hp t (S.scaling L v) := by
  simp only [S.cylinder_apply]
  apply character_intertwine _ _ (unitaryOp (S.scaling L)) _ (bb_comp (waveBB t) hp) v
  intro a z
  rw [S.joint_M, S.joint_M, resetDilate_assemble]
  let u := assemble b a
  change S.scaling L (S.displacement (configuration u) z) =
    S.displacement (configuration (resetDilateIso hL u)) (S.scaling L z)
  rw [scaling_displacement S hL (config_valid u),
    S.displacement_congr (dilate_valid hL (config_valid u)) (config_valid _)
      (resetDilate_configuration hL u).symm]

end QG.Scalar.Laboratory
