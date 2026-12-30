import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-! The exact action of the quadratic Wick factor on ordinary displacements. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-- Moving a displacement through a centered Wick quadratic changes the label
by the configuration drift of its translate. The scalar of the translated
Wick polynomial cancels the ordinary Weyl product phase. -/
theorem quadraticWick_displacement {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) {g : Amp} (hg : Amplitude g) (t : ℝ) (v : H.E) :
    let Q := P.quadraticPart
    let R := Q.translated (shift g)
    let a := configuration (R.drift t)
    Q.action S B t (S.displacement g v) =
      S.displacement (g + a) (Q.action S B t v) := by
  intro Q R a
  have hCenter : R.quadraticPart = Q := rfl
  rw [Q.action_translate S B hg, R.action_split S B, hCenter, map_smul]
  change wave t R.r • S.displacement g (S.displacement a (Q.action S B t v)) = _
  rw [S.displacement_mul hg (config_valid _), smul_smul]
  have hInner := shift_inner (R.drift t) hg
  have hDrift : ⟪R.drift t, shift g⟫_ℝ = -t * (2 * Q.B (shift g) (shift g)) := by
    let w : realFrameSpace := riesz R.L
    change ⟪(-t) • w, shift g⟫_ℝ = _
    have hw : ⟪w, shift g⟫_ℝ = R.L (shift g) :=
      riesz_apply (R.L : realFrameSpace →L[ℝ] ℝ) (shift g)
    calc
      _ = (-t) * ⟪w, shift g⟫_ℝ := real_inner_smul_left w (shift g) (-t)
      _ = _ := by rw [hw]; simp [R, Q, WickForm.translated, WickForm.quadraticPart, smul_apply]
  have hr : R.r = Q.B (shift g) (shift g) := by
    simp [R, Q, WickForm.translated, WickForm.quadraticPart]
  rw [show configuration (R.drift t) = a from rfl, hDrift] at hInner
  have hIm : (pairAmp g a).im = t * R.r := by
    have hc := congrArg Complex.im (pair_conj a g)
    rw [Complex.conj_im] at hc
    rw [hr, ← hc]
    linarith
  rw [ordinaryPhase, hIm, wave, ← Complex.exp_add]
  rw [show Complex.I * ↑(t * R.r) + -Complex.I * ↑(t * R.r) = 0 by ring,
    Complex.exp_zero, one_smul]

end QG.Scalar.Integration
