import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

/-! Additivity and scaling of the comoving quadratic kick action. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

/-- Adding two valid kick labels composes their quadratic actions at the
same time. -/
theorem kick_action_add {H : Hilbert} {c : Constants} (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) {l : ℝ} (hl : 0 < l) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (τ : ℝ) (v : H.E) :
    (responseLargeKickQuadratic A hl (f+g)).action S B τ v =
      (responseLargeKickQuadratic A hl f).action S B τ
        ((responseLargeKickQuadratic A hl g).action S B τ v) := by
  let input (a : Amp) := dilate l (l • a)
  let Q := responseLargeKickQuadratic A hl
  have hInput : input (f+g) = input f + input g := by
    change dilate l ((l : ℂ) • (f+g)) = _
    rw [smul_add, dilate_add_amp]
    rfl
  have hShift : shift (input (f+g)) = shift (input f) + shift (input g) := by
    rw [hInput, shift_add (dilate_valid hl (line_valid hf l)) (dilate_valid hl (line_valid hg l))]
  have hBil (u w : realFrameSpace) : (Q (f+g)).B u w = (Q f).B u w + (Q g).B u w := by
    let D := dilationFrame hl
    change (A.form (shift (input (f+g)))).B (D u) (D w) =
      (A.form (shift (input f))).B (D u) (D w) + (A.form (shift (input g))).B (D u) (D w)
    rw [hShift]
    simp only [A.form_B, map_add, add_apply, mul_add]
  have hLin (a : Amp) (u : realFrameSpace) : (Q a).L u = 0 := rfl
  have hConst (a : Amp) : (Q a).r = 0 := rfl
  refine (WickForm.action_add S B (Q f) (Q g) (Q (f+g)) ?_ τ v).symm
  intro n a
  simp only [WickForm.poly_eq, hBil, hLin, hConst, add_zero, Finset.sum_add_distrib]
  ring

/-- Multiplying the kick label by a real scalar multiplies the time of
the same quadratic action. -/
theorem kick_action_smul {H : Hilbert} {c : Constants} (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) {l : ℝ} (hl : 0 < l) {f : Amp} (hf : Amplitude f)
    (t τ : ℝ) (v : H.E) :
    (responseLargeKickQuadratic A hl (t • f)).action S B τ v =
      (responseLargeKickQuadratic A hl f).action S B (τ*t) v := by
  let input (a : Amp) := dilate l (l • a)
  have hfInput : Amplitude (input f) := dilate_valid hl (line_valid hf l)
  have hInput : input (t • f) = (t : ℂ) • input f := by
    change dilate l ((l : ℂ) • ((t : ℂ) • f)) = _
    rw [smul_comm (l : ℂ) (t : ℂ), dilate_smul_amp]
    rfl
  change ((A.form (shift (input (t • f)))).quadraticPart.pullback (dilationFrame hl)).action S B τ v =
    ((A.form (shift (input f))).quadraticPart.pullback (dilationFrame hl)).action S B (τ*t) v
  simp only [← WickForm.action_pullback_dilation S B hl, hInput,
    A.wick_quadratic_smul S B hfInput]

end QG.Scalar.Fields
