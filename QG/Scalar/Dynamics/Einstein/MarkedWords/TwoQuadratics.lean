import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
import QG.Scalar.Fields.Operators.Ordinary

/-! Two centered Wick actions give the exact cut Weyl, before and after dilation. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields
open private riesz riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Translation of the first quadratic produces the full cut drift and
scalar phase. The two centered actions add up to the cut time. -/
theorem cut_weyl_two_quadratics {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {g : Amp} (hg : Amplitude g) (v : H.E) :
    let Q := (A.form (shift g)).quadraticPart
    let τ := -1/c.hbar
    A.W S B g v = S.displacement ((1/3 : ℝ) • g)
      (Q.action S B (τ * (3/4)) (S.displacement ((2/3 : ℝ) • g)
        (Q.action S B (τ * (1/4)) v))) := by
  intro Q τ
  let d := shift g
  let P := A.form d
  let R := Q.translated (shift ((2/3 : ℝ) • g))
  let t := τ * (3/4)
  let s := τ * (1/4)
  have hShift : shift ((2/3 : ℝ) • g) = (2/3 : ℝ) • d := shift_smul _ hg
  have hLinear : R.L = (4/3 : ℝ) • P.L := by
    ext w
    change ((0 : WhiteLinear) + (2 : ℝ) • P.B (shift ((2/3 : ℝ) • g))) w = _
    rw [hShift]
    simp only [zero_add, map_smul, smul_apply, smul_eq_mul, P, A.form_B, A.form_L]
    ring
  have hScalar : R.r = (4/3 : ℝ) * P.r := by
    change 0 + (0 : WhiteLinear) (shift ((2/3 : ℝ) • g)) +
      P.B (shift ((2/3 : ℝ) • g)) (shift ((2/3 : ℝ) • g)) = _
    rw [hShift]
    simp only [zero_apply, zero_add, map_smul, smul_apply, smul_eq_mul, P, A.form_B, A.form_r]
    ring
  have hDrift : R.drift t = P.drift τ := by
    have hRiesz : riesz R.L = (4/3 : ℝ) • riesz P.L :=
      (congrArg (@riesz realFrameSpace _ _ _) hLinear).trans (riesz_smul P.L (4/3))
    simp only [WickForm.drift, hRiesz, smul_smul]
    rw [show -t * (4/3) = -τ by unfold t; ring]
  have hWave : wave t R.r = wave τ P.r := by
    unfold wave
    rw [show t * R.r = τ * P.r by rw [hScalar]; unfold t; ring]
  have hCenter : R.quadraticPart = Q := rfl
  have hAdd : t+s = τ := by unfold t s; ring
  have hg₂ : Amplitude ((2/3 : ℝ) • g) := amplitude_smul ((2/3 : ℝ) : ℂ) hg
  change S.displacement g (P.action S B τ v) = S.displacement ((1/3 : ℝ) • g)
    (Q.action S B t (S.displacement ((2/3 : ℝ) • g) (Q.action S B s v)))
  rw [Q.action_translate S B hg₂, ordinary_line S hg (1/3) (2/3),
    show (1/3 : ℝ) + 2/3 = 1 by norm_num, one_smul]
  change S.displacement g (P.action S B τ v) =
    S.displacement g (R.action S B t (Q.action S B s v))
  rw [R.action_split S B, hCenter, hDrift, hWave, Q.group S B, hAdd, P.action_split S B]

/-- On the undilated carrier, the two quadratic times are linear in the
incident strength. The two ordinary displacements use the original label. -/
theorem cut_weyl_scaled_split {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (b : ℝ) (v : H.E) :
    let Q := (A.form (shift (dilate L f))).quadraticPart.pullback (dilationFrame hL)
    let τ := -1/c.hbar
    (S.scaling L).symm (A.W S B (dilate L (b • f)) (S.scaling L v)) =
      S.displacement ((b/3 : ℝ) • f)
        (Q.action S B (τ * (3/4) * b) (S.displacement ((2*b/3 : ℝ) • f)
          (Q.action S B (τ * (1/4) * b) v))) := by
  intro Q τ
  let U := S.scaling L
  let g := dilate L (b • f)
  let y := dilate L f
  have hg : Amplitude g := dilate_valid hL (amplitude_smul (b : ℂ) hf)
  have hy : Amplitude y := dilate_valid hL hf
  have hG : g = b • y := dilate_smul_amp L (b : ℂ) f
  have hDisp (p : ℝ) (z : H.E) :
      S.displacement (p • g) (U z) = U (S.displacement ((p*b) • f) z) := by
    have hAmp : p • g = dilate L ((p*b) • f) := by
      rw [hG, ← mul_smul]
      exact (dilate_smul_amp L ((p*b : ℝ) : ℂ) f).symm
    rw [hAmp]
    exact (S.scaling_displacement hL (amplitude_smul ((p*b : ℝ) : ℂ) hf) z).symm
  have hQuad (t : ℝ) (z : H.E) :
      (A.form (shift g)).quadraticPart.action S B t (U z) = U (Q.action S B (t*b) z) := by
    have hRay : g = (b : ℂ) • y := hG
    rw [hRay, A.wick_quadratic_smul S B hy b t (U z)]
    exact U.symm_apply_eq.mp
      ((A.form (shift y)).quadraticPart.action_pullback_dilation S B hL (t*b) z)
  change U.symm (A.W S B g (U v)) = S.displacement ((b/3 : ℝ) • f)
    (Q.action S B (τ * (3/4) * b) (S.displacement ((2*b/3 : ℝ) • f)
      (Q.action S B (τ * (1/4) * b) v)))
  rw [cut_weyl_two_quadratics A S B hg, hQuad, hDisp, hQuad, hDisp,
    LinearIsometryEquiv.symm_apply_apply, show (1/3 : ℝ)*b = b/3 by ring,
    show (2/3 : ℝ)*b = 2*b/3 by ring]

end QG.Scalar.Dynamics.Einstein
