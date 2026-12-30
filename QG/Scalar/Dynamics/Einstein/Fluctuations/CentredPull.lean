import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameLine
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick

/-! The exact fitted phase of a kick or probe conjugated through either incoming frame. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Dynamics.Einstein (cutEntry cutFrame)
open private marked_field_commute instantaneous_pair_toAmp
  from QG.Scalar.Fields.Operators.MarkedInstantaneous
open private cis_mul from QG.Scalar.Fields.Reconstruction.ReadingTransfer

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}

private theorem response_fitted_pull (w : Field x) (U : Unitary x.H x.H)
    (hx : x.θ.boundary = A.boundary S B) {L : ℝ} (hL : 0 < L)
    {y f : Amp} (hy : Amplitude (toAmp c y)) (hf : Amplitude f) (r : ℝ) :
    let V := U.trans (cutFrame w L y).symm
    let T := unitaryOp (w.W (r • dilate L f))
    pullOp U T = cis (L * r * ell c f y) • pullOp V (pullOp (cutEntry x L) T) := by
  intro V T
  let E := cutEntry x L
  let g := L • dilate L (toAmp c y)
  have hg : Amplitude g := line_valid (dilate_valid hL hy) L
  have hp : 2 * (pairAmp g (r • dilate L f)).im = L * r * ell c f y := by
    change 2 * (pairAmp ((L : ℂ) • dilate L (toAmp c y)) ((r : ℂ) • dilate L f)).im = _
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, dilate_pair hL,
      ell, instantaneous_pair_toAmp]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hFrame (v : x.H.E) : U (V.symm v) = w.W g (E v) := by
    change U (U.symm (w.W g (E v))) = _
    exact U.apply_symm_apply _
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (w.W (r • dilate L f) (U v)) =
    cis (L * r * ell c f y) • V.symm (E.symm (w.W (r • dilate L f) (E (V v))))
  apply U.injective
  rw [U.apply_symm_apply, map_smul, hFrame, E.apply_symm_apply]
  have hInput : U v = w.W g (E (V v)) :=
    (congrArg U (V.symm_apply_apply v)).symm.trans (hFrame (V v))
  rw [hInput, marked_field_commute w A S B hx (line_valid (dilate_valid hL hf) r) hg, hp]

/-- Centering at the fitted point removes the full kick phase in the common entry frame. -/
theorem response_centred_kick (w : Field x) (U : Unitary x.H x.H)
    (hx : x.θ.boundary = A.boundary S B) {L : ℝ} (hL : 0 < L)
    {y : Amp} (hy : Amplitude (toAmp c y)) (z : Label) :
    let f := amplitude c.hbar z
    let V := U.trans (cutFrame w L y).symm
    ∀ t, responseFrameLine w U (L • dilate L f) (L^2 * ell c f y) t =
      pullOp V (responseFrameLine w (cutEntry x L) (L • dilate L f) 0 t) := by
  intro f V t
  let T := unitaryOp (w.W (t • (L • dilate L f)))
  have hPhase : L * (t * L) * ell c f y = t * (L^2 * ell c f y) := by ring
  have hPull : pullOp U T = cis (t * (L^2 * ell c f y)) • pullOp V (pullOp (cutEntry x L) T) := by
    have hf : Amplitude f := amplitude_valid c.quantum z
    simpa only [T, V, ← smul_smul, hPhase] using response_fitted_pull w U hx hL hy hf (t * L)
  change cis (-(t * (L^2 * ell c f y))) • pullOp U T =
    pullOp V (cis (-(t * 0)) • pullOp (cutEntry x L) T)
  rw [hPull, smul_smul, ← cis_mul, neg_add_cancel]
  simp [cis]

/-- The probe with the fitted scalar subtracted is the zero-centre probe difference
pulled through the fitted cut, multiplied by that same scalar phase. -/
theorem response_centred_probe (w : Field x) (U : Unitary x.H x.H)
    (hx : x.θ.boundary = A.boundary S B) {L : ℝ} (hL : 0 < L)
    {y : Amp} (hy : Amplitude (toAmp c y)) (z : Label) :
    let f := amplitude c.hbar z
    let V := U.trans (cutFrame w L y).symm
    let q := cis (ell c f y)
    let T := unitaryOp (w.W (responseProbe L f))
    pullOp U T - q • 1 = q • pullOp V (pullOp (cutEntry x L) T - 1) := by
  intro f V q T
  have hPull : pullOp U T = q • pullOp V (pullOp (cutEntry x L) T) := by
    have hf : Amplitude f := amplitude_valid c.quantum z
    simpa only [q, T, V, responseProbe, mul_inv_cancel₀ hL.ne', one_mul] using
      response_fitted_pull w U hx hL hy hf L⁻¹
  rw [hPull]
  apply ContinuousLinearMap.ext
  intro v
  let E := cutEntry x L
  change q • V.symm (E.symm (T (E (V v)))) - q • v =
    q • V.symm (E.symm (T (E (V v))) - V v)
  rw [map_sub, V.symm_apply_apply, smul_sub]

end QG.Scalar.Fields
