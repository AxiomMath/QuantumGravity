import QG.Scalar.Measurements.Area.Synthesis.WhiteShift
import QG.Scalar.Measurements.Area.Modular.AreaWickComovingHalfGraph

/-! The physical half-imaginary Weyl vacuum column with the Wick multiplier
on the left, in the original comoving Gaussian representation. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Laboratory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

open private riesz riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

variable {c : Constants} {x : Realized c}

/-- The scaled shear in the white coordinates of the comoving carrier.
Its one-slot contraction is a continuous real functional. -/
def scaledShear (A : Shear c) {L : ℝ} (hL : 0 < L) (u v : realFrameSpace) :
    QG.Boson.WhiteLinear :=
  (6 * L : ℝ) •
    (A.A (dilationFrame hL u) (dilationFrame hL v)).comp
      (dilationFrame hL).toContinuousLinearEquiv.toContinuousLinearMap

theorem scaledShear_apply (A : Shear c) {L : ℝ} (hL : 0 < L) (u v z : realFrameSpace) :
    scaledShear A hL u v z =
      (6 * L) * A.A (dilationFrame hL u) (dilationFrame hL v) (dilationFrame hL z) := rfl

/-- The remaining-slot vector of the same scaled shear. -/
def scaledShearVector (A : Shear c) {L : ℝ} (hL : 0 < L) (u v : realFrameSpace) :
    realFrameSpace := riesz (scaledShear A hL u v)

/-- The centered Wick quadratic of the actual comoving Weyl. The factor
`-L/ℏ` turns its kernel `3 A` into `-B_L/(2ℏ)`. -/
def physicalCenteredWick (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (u : realFrameSpace) (y : ℕ → ℝ) : ℝ :=
  (-L / c.hbar) *
    ((areaComovingWickForm A hL (whiteShiftAmplitude u)).quadraticPart.random b) y

theorem physicalCenteredWick_kernel (A : Shear c) {L : ℝ} (hL : 0 < L)
    (u v z : realFrameSpace) :
    (-L / c.hbar) * (areaComovingWickForm A hL (whiteShiftAmplitude u)).B v z =
      -(scaledShear A hL u v z) / (2 * c.hbar) := by
  change (-L / c.hbar) * (A.form (shift (dilate L (whiteShiftAmplitude u)))).B
    (dilationFrame hL v) (dilationFrame hL z) = _
  rw [whiteShiftAmplitude_dilated_shift hL, A.form_B, scaledShear_apply]
  ring

set_option maxHeartbeats 900000 in
private theorem translatedWhiteForm_linear (A : Shear c) {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    ((areaComovingWickForm A hL (whiteShiftAmplitude u)).translated (-u)).L =
      (-(1 / (2 * L)) : ℝ) • scaledShear A hL u u := by
  ext y
  have he := whiteShiftAmplitude_dilated_shift hL u
  let D := dilationFrame hL
  change (A.form (shift (dilate L (whiteShiftAmplitude u)))).L (D y) +
    2 * (A.form (shift (dilate L (whiteShiftAmplitude u)))).B (D (-u)) (D y) = _
  have hd : D (-u) = -(D u) := D.map_neg u
  rw [he, A.form_L, A.form_B, hd]
  simp only [map_neg, neg_apply]
  simp only [smul_apply, smul_eq_mul, scaledShear_apply]
  change _ = -(1 / (2 * L)) * (6 * L * A.A (D u) (D u) (D y))
  field_simp [hL.ne']
  ring

set_option maxHeartbeats 900000 in
private theorem translatedWhiteForm_scalar (A : Shear c) {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    ((areaComovingWickForm A hL (whiteShiftAmplitude u)).translated (-u)).r =
      scaledShear A hL u u u / (6 * L) := by
  have he := whiteShiftAmplitude_dilated_shift hL u
  let D := dilationFrame hL
  change (A.form (shift (dilate L (whiteShiftAmplitude u)))).r +
    (A.form (shift (dilate L (whiteShiftAmplitude u)))).L (D (-u)) +
    (A.form (shift (dilate L (whiteShiftAmplitude u)))).B (D (-u)) (D (-u)) = _
  have hd : D (-u) = -(D u) := D.map_neg u
  rw [he, A.form_r, A.form_L, A.form_B, hd]
  simp only [map_neg, neg_apply, scaledShear_apply]
  change _ = 6 * L * A.A (D u) (D u) (D u) / (6 * L)
  field_simp [hL.ne']
  ring

private theorem translatedWhiteForm_drift (A : Shear c) {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    ((areaComovingWickForm A hL (whiteShiftAmplitude u)).translated (-u)).drift (-1 / c.hbar) =
      (-(1 / (L * (2 * c.hbar))) : ℝ) • scaledShearVector A hL u u := by
  rw [WickForm.drift, translatedWhiteForm_linear]
  have h := riesz_smul (scaledShear A hL u u)
    (-(1 / (2 * L)))
  change riesz ((-(1 / (2 * L)) : ℝ) • scaledShear A hL u u) =
    (-(1 / (2 * L)) : ℝ) • scaledShearVector A hL u u at h
  rw [h, smul_smul]
  congr 1
  ring

private theorem translated_neg_cancel (P : WickForm) (u : realFrameSpace) :
    (P.translated (-u)).translated u = P := by
  cases P with
  | mk B F r hs hB =>
    simp only [WickForm.translated, WickForm.mk.injEq, true_and]
    constructor
    · ext y
      simp only [add_apply,
        smul_apply, smul_eq_mul, map_neg, neg_apply]
      ring
    · simp only [add_apply,
        smul_apply, smul_eq_mul, map_neg, neg_apply]
      ring

/-- The exact left-Wick formula for the actual physical Weyl of a fixed
deterministic white displacement, evaluated on the ordinary vacuum. -/
theorem gaussian_pulledWeyl_whiteShift (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary S b)
    {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    ∀ᵐ y ∂Gaussian.law,
      S.gaussian b (pulledWeyl w L (whiteShiftAmplitude u) S.vac) y =
        Complex.exp ((whiteLinear b u y : ℂ) / 2 - (‖u‖ : ℂ)^2 / 4 +
          Complex.I * (((physicalCenteredWick A hL b u y +
            whiteLinear b (scaledShearVector A hL u u) y / (2 * c.hbar) -
            scaledShear A hL u u u / (6 * c.hbar)) / L : ℝ) : ℂ)) := by
  let f := whiteShiftAmplitude u
  let P := areaComovingWickForm A hL f
  let R := P.translated (-u)
  let τ := -1 / c.hbar
  let t := -(1 / (L * (2 * c.hbar)))
  let k := scaledShearVector A hL u u
  let v := S.displacement f S.vac
  have hf : Amplitude f := whiteShiftAmplitude_valid u
  have hLeft : pulledWeyl w L f S.vac = R.action S b τ v := by
    rw [pulledWeyl_apply w A S b hBoundary hL hf, R.action_translate S b hf,
      whiteShiftAmplitude_shift]
    have hR : R.translated u = P := translated_neg_cancel P u
    rw [hR]
    rfl
  have hDrift : R.drift τ = t • k := translatedWhiteForm_drift A hL u
  have hQ : R.quadraticPart = P.quadraticPart := rfl
  change ∀ᵐ y ∂Gaussian.law, S.gaussian b (pulledWeyl w L f S.vac) y = _
  rw [hLeft, R.action_split, hDrift, hQ, map_smul]
  filter_upwards [Lp.coeFn_smul (wave τ R.r)
    (S.gaussian b (S.M (t • k) (P.quadraticPart.action S b τ v))),
    gaussian_configuration_mul S b k t (P.quadraticPart.action S b τ v),
    P.quadraticPart.gaussian_action b S τ v, gaussian_whiteShift_displacement S b u] with y hs hm hq hv
  rw [hs, Pi.smul_apply, smul_eq_mul, hm, hq]
  change S.gaussian b v y = _ at hv
  rw [hv, wave, wave, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hr : R.r = scaledShear A hL u u u / (6 * L) := translatedWhiteForm_scalar A hL u
  rw [hr]
  simp only [physicalCenteredWick, t, τ, k, P, f]
  push_cast
  field_simp [hL.ne', c.quantum.ne']
  ring

end QG.Scalar.Measurements.Area.Synthesis
