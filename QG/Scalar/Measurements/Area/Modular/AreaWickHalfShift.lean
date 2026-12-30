import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-! The literal comoving Wick defect with the linear term absorbed by an ordinary half shift. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private affinePart affine_poly affine_action riesz from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

private theorem areaWick_double_half (S : Sectors H) {f : Amp} (hf : Amplitude f)
    (v : H.E) :
    S.displacement ((1/2 : ℂ) • f) (S.displacement ((1/2 : ℂ) • f) v) =
      S.displacement f v := by
  let g := (1/2 : ℂ) • f
  have hg : Amplitude g := amplitude_smul _ hf
  have hgg : g + g = f := by
    dsimp only [g]
    rw [← add_smul, show (1/2 : ℂ) + 1/2 = 1 by norm_num, one_smul]
  have hPhase : ordinaryPhase g g = 1 := by
    rw [ordinaryPhase, pair_norm_sq hg]
    simp [pow_two, Complex.mul_im]
  rw [S.displacement_mul hg hg, hPhase, one_smul, hgg]

private theorem areaWick_half_form {c : Constants} (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) (d : realFrameSpace) (t : ℝ) (v : H.E) :
    (A.form d).action S B t v = wave t ((A.form d).r / 4) •
      ((A.form d).quadraticPart.translated ((1/2 : ℝ) • d)).action S B t v := by
  let P := A.form d
  let T := P.quadraticPart.translated ((1/2 : ℝ) • d)
  have hpoly (n : ℕ) (a : Fin n → ℝ) :
      P.poly B n a = (affinePart 0 (P.r / 4)).poly B n a + T.poly B n a := by
    rw [affine_poly, WickForm.poly_eq, WickForm.poly_eq]
    simp only [T, P, WickForm.translated, WickForm.quadraticPart, zero_apply,
      smul_apply, smul_eq_mul, zero_add, A.form_B, A.form_L, A.form_r, map_smul]
    ring
  rw [← (affinePart 0 (P.r / 4)).action_add S B T P hpoly,
    affine_action]
  have hzero : riesz (0 : WhiteLinear) = 0 :=
    map_zero (InnerProductSpace.toDual ℝ _).symm
  rw [hzero, smul_zero, S.M_zero]

/-- On the original sectors the actual nonlinear Weyl vacuum defect is a
single centered quadratic and a scalar phase between two identical ordinary
half displacements. The scalar is one quarter of the literal Wick scalar. -/
theorem areaWick_comoving_half_shift {c : Constants} (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    let d := shift (dilate L f)
    let Q := (A.form d).quadraticPart.pullback (dilationFrame hL)
    let t := -1 / c.hbar
    let g := (1/2 : ℂ) • f
    let v := S.displacement g S.vac
    (S.scaling L).symm (A.W S B (dilate L f) S.vac - S.displacement (dilate L f) S.vac) =
      S.displacement g (wave t ((A.form d).r / 4) • Q.action S B t v - v) := by
  intro d Q t g v
  let F := dilate L f
  let G := (1/2 : ℂ) • F
  let P := A.form d
  have hF : Amplitude F := dilate_valid hL hf
  have hG : Amplitude G := amplitude_smul _ hF
  have hg : Amplitude g := amplitude_smul _ hf
  have hDG : dilate L g = G := dilate_smul_amp L _ _
  have hshift : shift G = (1/2 : ℝ) • d := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using shift_smul (1/2) hF
  have hW : A.W S B F S.vac =
      S.displacement G (wave t (P.r / 4) • P.quadraticPart.action S B t
        (S.displacement G S.vac)) := by
    rw [A.W_apply, Shear.twist]
    change S.displacement F (P.action S B t S.vac) = _
    rw [areaWick_half_form A S B d, ← hshift]
    let u := P.quadraticPart.action S B t (S.displacement G S.vac)
    have hu : S.displacement G ((P.quadraticPart.translated (shift G)).action S B t S.vac) = u :=
      (P.quadraticPart.action_translate S B hG t S.vac).symm
    change S.displacement F (wave t (P.r / 4) •
      (P.quadraticPart.translated (shift G)).action S B t S.vac) =
        S.displacement G (wave t (P.r / 4) • u)
    rw [← areaWick_double_half S hF, map_smul (S.displacement G), hu]
  have hscale (u : H.E) : (S.scaling L).symm (S.displacement G u) =
      S.displacement g ((S.scaling L).symm u) := by
    apply (S.scaling L).injective
    rw [LinearIsometryEquiv.apply_symm_apply, S.scaling_displacement hL hg,
      LinearIsometryEquiv.apply_symm_apply, hDG]
  have hv : (S.scaling L).symm (S.displacement G S.vac) = v := by
    rw [hscale, ← S.scaling_vac hL, LinearIsometryEquiv.symm_apply_apply]
  have hquad : (S.scaling L).symm (P.quadraticPart.action S B t (S.displacement G S.vac)) =
      Q.action S B t v := by
    rw [← hv, ← WickForm.action_pullback_dilation S B hL,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hW, ← areaWick_double_half S hF S.vac, ← map_sub, hscale, map_sub, map_smul, hquad, hv]

end QG.Scalar.Laboratory
