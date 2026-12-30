import QG.Scalar.Measurements.Area.Modular.AreaWickHalfShift

/-! The Wick half shift acts on every vector, in both coordinate systems. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Fields
open private areaWick_double_half areaWick_half_form from QG.Scalar.Measurements.Area.Modular.AreaWickHalfShift
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

/-- The literal physical Weyl is the centered quadratic and its scalar phase
between two identical ordinary half displacements. -/
theorem physical_weyl_half_shift {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {f : Amp} (hf : Amplitude f) (v : H.E) :
    let d := shift f
    let P := A.form d
    let t := -1 / c.hbar
    let g := (1/2 : ℂ) • f
    A.W S B f v =
      S.displacement g (wave t (P.r / 4) • P.quadraticPart.action S B t (S.displacement g v)) := by
  intro d P t g
  have hg : Amplitude g := amplitude_smul _ hf
  have hshift : shift g = (1/2 : ℝ) • d := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using shift_smul (1/2) hf
  rw [A.W_apply, Shear.twist]
  change S.displacement f (P.action S B t v) = _
  rw [areaWick_half_form A S B d, ← hshift]
  let u := P.quadraticPart.action S B t (S.displacement g v)
  have hu : S.displacement g ((P.quadraticPart.translated (shift g)).action S B t v) = u :=
    (P.quadraticPart.action_translate S B hg t v).symm
  change S.displacement f (wave t (P.r / 4) • (P.quadraticPart.translated (shift g)).action S B t v) =
    S.displacement g (wave t (P.r / 4) • u)
  rw [← areaWick_double_half S hf, map_smul (S.displacement g), hu]

/-- Pulling the difference of the physical and ordinary Weyls back by the
dilation leaves two ordinary half displacements of the original label. -/
theorem comoving_weyl_half_shift {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (v : H.E) :
    let d := shift (dilate L f)
    let Q := (A.form d).quadraticPart.pullback (dilationFrame hL)
    let t := -1 / c.hbar
    let g := (1/2 : ℂ) • f
    let u := S.displacement g v
    (S.scaling L).symm
        (A.W S B (dilate L f) (S.scaling L v) - S.scaling L (S.displacement f v)) =
      S.displacement g (wave t ((A.form d).r / 4) • Q.action S B t u - u) := by
  intro d Q t g u
  let F := dilate L f
  let G := (1/2 : ℂ) • F
  let P := A.form d
  have hg : Amplitude g := amplitude_smul _ hf
  have hDG : dilate L g = G := dilate_smul_amp L _ _
  have hScale (w : H.E) : S.displacement G (S.scaling L w) = S.scaling L (S.displacement g w) := by
    rw [← hDG, ← S.scaling_displacement hL hg]
  have hPull (w : H.E) : (S.scaling L).symm (S.displacement G w) =
      S.displacement g ((S.scaling L).symm w) := by
    apply (S.scaling L).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← hScale, LinearIsometryEquiv.apply_symm_apply]
  have hW : A.W S B F (S.scaling L v) =
      S.displacement G (wave t (P.r / 4) • P.quadraticPart.action S B t (S.displacement G (S.scaling L v))) :=
    physical_weyl_half_shift A S B (dilate_valid hL hf) _
  change (S.scaling L).symm (A.W S B F (S.scaling L v) - S.scaling L (S.displacement f v)) =
    S.displacement g (wave t (P.r / 4) • Q.action S B t u - u)
  rw [hW, map_sub, hPull, map_smul, hScale,
    WickForm.action_pullback_dilation S B hL, LinearIsometryEquiv.symm_apply_apply,
    ← areaWick_double_half S hf v, ← map_sub]

end QG.Scalar.Measurements.Laboratory
