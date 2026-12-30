import QG.Scalar.Laboratory.Paths.PathCCR
import QG.Scalar.Laboratory.Resets.ResetSymplecticCompletion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! White phase-space axes of the four frozen path reset pairs. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson ContinuousLinearMap

/-- The real part in the rotated white coordinates. The imaginary part
is half the displacement of the white coordinate. -/
def resetMomentum (f : Amp) : realFrameSpace :=
  (1 / 2 : ℝ) • shift (Complex.I • f)

private theorem reset_rotate_I (f : Amp) :
    rotateScalar (Complex.I • f) = Complex.I • rotateScalar f := by
  funext k a
  by_cases h : a = sc <;>
    simp only [rotateScalar, signAmp, undoScalar, h, ite_true, ite_false, Pi.smul_apply,
      smul_eq_mul]; ring

/-- This real decomposition allows a path reset to carry both momentum
and transverse traceless components. -/
theorem reset_white_decomposition {f : Amp} (hf : Amplitude f) :
    f =ᵐ[volume] configuration (resetMomentum f) +
      (Complex.I / 2) • configuration (shift f) := by
  have hI := shift_rep (amplitude_smul Complex.I hf)
  have hr := shift_rep hf
  change f =ᵐ[volume] _ + _
  rw [resetMomentum]
  have hrep : frameRep ((1 / 2 : ℝ) • shift (Complex.I • f)) =ᵐ[volume]
      ((1 / 2 : ℝ) : ℂ) • shiftAmp (Complex.I • f) :=
    (frameRep_smul ((1 / 2 : ℝ) : ℂ) _).trans (hI.const_smul _)
  unfold configuration
  rw [← undo_smul, ← undo_add]
  refine (EventuallyEq.of_eq (undo_rotate f).symm).trans (undo_congr ?_)
  filter_upwards [hrep, hr] with k hp hq
  funext a
  change rotateScalar f k a = frameRep ((1 / 2 : ℝ) •
    ((shift (Complex.I • f) : realFrameSpace) : RealFrameAmbient)) k a +
      (Complex.I / 2) * frameRep (shift f) k a
  rw [congrFun hp a, congrFun hq a]
  simp only [shiftAmp, reset_rotate_I, mate_smul_apply, Complex.conj_I, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- The physical amplitude pairing in the real white phase-space coordinates. -/
theorem reset_white_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    2 * (pairAmp f g).im =
      ⟪resetMomentum f, shift g⟫_ℝ - ⟪shift f, resetMomentum g⟫_ℝ := by
  have hmf := config_valid (resetMomentum f)
  have hqf := config_valid (shift f)
  have hmg := config_valid (resetMomentum g)
  have hqg := config_valid (shift g)
  rw [realFrame_pair_congr (reset_white_decomposition hf) (reset_white_decomposition hg),
    pair_add_left hmf (amplitude_smul _ hqf) (amplitude_add hmg (amplitude_smul _ hqg)),
    pair_add_right hmg (amplitude_smul _ hqg) hmf, pair_smul_left,
    pair_add_right hmg (amplitude_smul _ hqg) hqf]
  simp only [pair_smul_right, config_pair, Complex.add_im, Complex.mul_im, Complex.add_re,
    Complex.mul_re, map_div₀, Complex.conj_I, map_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im,
    Complex.normSq_ofNat, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

variable {c : Constants} {l : Layout} {r : ℝ} (R : Reset l r c)

private def resetQ (i : Paths.Slot) : Amp := amplitude c.hbar (R.q i)

private def resetP (i : Paths.Slot) : Amp := amplitude c.hbar (legLoad l r i)

private theorem resetP_shift (i : Paths.Slot) : shift (resetP (c := c) (l := l) (r := r) i) = 0 := by
  apply shift_zero_of_commuting c.quantum
  funext k a
  have hz : transform (0 : Test) k = 0 := by
    rw [← Labels.transformSchwartz_apply, map_zero, zero_apply]
  rcases a with ij | u
  · simpa [legLoad, momentumPulse, commutingShift, fourierSlice, sc] using hz
  · cases u
    simp [legLoad, momentumPulse, commutingShift, fourierSlice_zero, sc]

private theorem reset_amplitude_pair (z w : Label) :
    2 * (pairAmp (amplitude c.hbar z) (amplitude c.hbar w)).im = sigma z w / c.hbar := by
  apply (eq_div_iff c.quantum.ne').mpr
  rw [amplitude_sigma c.quantum]
  ring

open private reset_pair_zero from QG.Scalar.Laboratory.Paths.PathCCR

/-- The physical kick momentum is dual to the actual reset
translation in all four slots. -/
theorem reset_slot_dual (i j : Paths.Slot) :
    ⟪resetMomentum (resetP (c := c) (l := l) (r := r) i), shift (resetQ R j)⟫_ℝ =
      if i = j then 1 else 0 := by
  have h := reset_white_pair (amplitude_valid c.quantum (legLoad l r i))
    (amplitude_valid c.quantum (R.q j))
  change _ = ⟪resetMomentum (resetP i), shift (resetQ R j)⟫_ℝ -
    ⟪shift (resetP i), resetMomentum (resetQ R j)⟫_ℝ at h
  rw [resetP_shift, inner_zero_left, sub_zero, reset_amplitude_pair,
    PathOrthogonality.reset_leg_pair] at h
  rw [← h]
  by_cases hij : i = j <;> simp [hij, c.quantum.ne']

/-- The momentum block of the four true reset translations is symmetric. -/
theorem reset_slot_isotropic (i j : Paths.Slot) :
    ⟪shift (resetQ R i), resetMomentum (resetQ R j)⟫_ℝ =
      ⟪resetMomentum (resetQ R i), shift (resetQ R j)⟫_ℝ := by
  have h := reset_white_pair (amplitude_valid c.quantum (R.q i))
    (amplitude_valid c.quantum (R.q j))
  rw [reset_amplitude_pair, reset_pair_zero R, zero_div] at h
  exact (sub_eq_zero.mp h.symm).symm

abbrev PathResetCoordinates := EuclideanSpace ℝ Paths.Slot

private def resetCoordinateMap (u : Paths.Slot → realFrameSpace) :
    PathResetCoordinates →L[ℝ] realFrameSpace :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.basisFun Paths.Slot ℝ).toBasis.constr ℝ u)

private theorem resetCoordinateMap_basis (u : Paths.Slot → realFrameSpace) (i : Paths.Slot) :
    resetCoordinateMap u ((EuclideanSpace.basisFun Paths.Slot ℝ) i) = u i :=
  (EuclideanSpace.basisFun Paths.Slot ℝ).toBasis.constr_basis ℝ u i

/-- The translation map of the actual reset quadratures. -/
def pathResetTranslation : PathResetCoordinates →L[ℝ] realFrameSpace :=
  resetCoordinateMap fun i => shift (resetQ R i)

/-- The momentum component carried by the actual reset quadratures. -/
def pathResetDrift : PathResetCoordinates →L[ℝ] realFrameSpace :=
  resetCoordinateMap fun i => resetMomentum (resetQ R i)

/-- The momentum map of the four physical load legs. -/
def pathResetLeg : PathResetCoordinates →L[ℝ] realFrameSpace :=
  resetCoordinateMap fun i => resetMomentum (resetP (c := c) (l := l) (r := r) i)

theorem pathResetTranslation_basis (i : Paths.Slot) :
    pathResetTranslation R ((EuclideanSpace.basisFun Paths.Slot ℝ) i) = shift (resetQ R i) :=
  resetCoordinateMap_basis _ i

theorem pathResetDrift_basis (i : Paths.Slot) :
    pathResetDrift R ((EuclideanSpace.basisFun Paths.Slot ℝ) i) = resetMomentum (resetQ R i) :=
  resetCoordinateMap_basis _ i

theorem pathResetLeg_basis (i : Paths.Slot) :
    pathResetLeg (c := c) (l := l) (r := r) ((EuclideanSpace.basisFun Paths.Slot ℝ) i) =
      resetMomentum (resetP (c := c) (l := l) (r := r) i) :=
  resetCoordinateMap_basis _ i

private theorem reset_coordinate_comp_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P U : PathResetCoordinates →L[ℝ] E)
    (h : ∀ i j : Paths.Slot,
      ⟪P ((EuclideanSpace.basisFun Paths.Slot ℝ) i),
        U ((EuclideanSpace.basisFun Paths.Slot ℝ) j)⟫_ℝ = if i = j then 1 else 0) :
    P.adjoint.comp U = ContinuousLinearMap.id ℝ PathResetCoordinates := by
  let b := EuclideanSpace.basisFun Paths.Slot ℝ
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro j
  apply PiLp.ext
  intro i
  change (P.adjoint (U (b j))) i = b j i
  calc
    _ = ⟪b i, P.adjoint (U (b j))⟫_ℝ := (EuclideanSpace.basisFun_inner _ _ _ _).symm
    _ = ⟪P (b i), U (b j)⟫_ℝ := P.adjoint_inner_right _ _
    _ = b j i := by rw [h, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private theorem reset_coordinate_comp_selfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U W : PathResetCoordinates →L[ℝ] E)
    (h : ∀ i j : Paths.Slot,
      ⟪U ((EuclideanSpace.basisFun Paths.Slot ℝ) i),
        W ((EuclideanSpace.basisFun Paths.Slot ℝ) j)⟫_ℝ =
      ⟪W ((EuclideanSpace.basisFun Paths.Slot ℝ) i),
        U ((EuclideanSpace.basisFun Paths.Slot ℝ) j)⟫_ℝ) :
    (U.adjoint.comp W).adjoint = U.adjoint.comp W := by
  let b := EuclideanSpace.basisFun Paths.Slot ℝ
  rw [adjoint_comp, adjoint_adjoint]
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro j
  apply PiLp.ext
  intro i
  change (W.adjoint (U (b j))) i = (U.adjoint (W (b j))) i
  calc
    _ = ⟪b i, W.adjoint (U (b j))⟫_ℝ := (EuclideanSpace.basisFun_inner _ _ _ _).symm
    _ = ⟪W (b i), U (b j)⟫_ℝ := W.adjoint_inner_right _ _
    _ = ⟪U (b i), W (b j)⟫_ℝ := (h i j).symm
    _ = ⟪b i, U.adjoint (W (b j))⟫_ℝ := (U.adjoint_inner_right _ _).symm
    _ = _ := EuclideanSpace.basisFun_inner _ _ _ _

set_option maxHeartbeats 800000 in
/-- The physical momentum read gives the exact four reset coordinates on
the reset translations, including in the presence of TT components. -/
theorem pathResetLeg_adjoint_comp_translation :
    (pathResetLeg (c := c) (l := l) (r := r)).adjoint.comp (pathResetTranslation R) =
      ContinuousLinearMap.id ℝ PathResetCoordinates := by
  apply reset_coordinate_comp_id
  intro i j
  exact (congrArg₂ (inner ℝ) (pathResetLeg_basis (c := c) (l := l) (r := r) i)
    (pathResetTranslation_basis R j)).trans (reset_slot_dual R i j)

set_option maxHeartbeats 800000 in
theorem pathResetTranslation_adjoint_comp_drift :
    ((pathResetTranslation R).adjoint.comp (pathResetDrift R)).adjoint =
      (pathResetTranslation R).adjoint.comp (pathResetDrift R) := by
  apply reset_coordinate_comp_selfAdjoint
  intro i j
  exact (congrArg₂ (inner ℝ) (pathResetTranslation_basis R i) (pathResetDrift_basis R j)).trans
    ((reset_slot_isotropic R i j).trans
      (congrArg₂ (inner ℝ) (pathResetDrift_basis R i) (pathResetTranslation_basis R j)).symm)

/-- One symmetric finite-rank correction straightens the reset axes and
fixes the four physical load axes. -/
def pathResetMomentumCorrection : realFrameSpace →L[ℝ] realFrameSpace :=
  resetSymmetricExtension (pathResetTranslation R) (pathResetDrift R)
    (pathResetLeg (c := c) (l := l) (r := r)).adjoint

theorem pathResetMomentumCorrection_adjoint :
    (pathResetMomentumCorrection R).adjoint = pathResetMomentumCorrection R :=
  resetSymmetricExtension_adjoint _ _ _ (pathResetTranslation_adjoint_comp_drift R)

set_option maxHeartbeats 800000 in
/-- These are the frozen labels at the original, comoving mark. -/
theorem pathResetMomentumCorrection_axes (i : Paths.Slot) :
    let S := resetRemoveMomentum (pathResetMomentumCorrection R)
    S (shift (amplitude c.hbar (R.q i)), resetMomentum (amplitude c.hbar (R.q i))) =
      (shift (amplitude c.hbar (R.q i)), 0) ∧
    S (shift (amplitude c.hbar (legLoad l r i)), resetMomentum (amplitude c.hbar (legLoad l r i))) =
      (0, resetMomentum (amplitude c.hbar (legLoad l r i))) := by
  let b := EuclideanSpace.basisFun Paths.Slot ℝ
  let F := resetRemoveMomentum (pathResetMomentumCorrection R)
  have hU := pathResetTranslation_basis R i
  have hW := pathResetDrift_basis R i
  have h := (resetRemoveMomentum_axes (pathResetTranslation R) (pathResetDrift R)
    (pathResetLeg (c := c) (l := l) (r := r)).adjoint
    (pathResetLeg_adjoint_comp_translation R) (pathResetTranslation_adjoint_comp_drift R)
    (b i) (b i)).1
  change F (pathResetTranslation R (b i), pathResetDrift R (b i)) =
    (pathResetTranslation R (b i), 0) at h
  constructor
  · exact (congrArg F (Prod.ext hU hW)).symm.trans
      (h.trans (congrArg (fun z : realFrameSpace => (z, (0 : realFrameSpace))) hU))
  · change F (shift (resetP i), resetMomentum (resetP i)) = (0, resetMomentum (resetP i))
    rw [resetP_shift]
    change ((0 : realFrameSpace), resetMomentum (resetP i) -
      pathResetMomentumCorrection R 0) = (0, resetMomentum (resetP i))
    simp only [map_zero, sub_zero]

end QG.Scalar.Laboratory
