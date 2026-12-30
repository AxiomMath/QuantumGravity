import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-! Extracting the translation of the last quadratic factor. -/

noncomputable section

namespace QG.Boson.Shear

open ScalarModel
open private riesz riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-- The quadratic-strength translation of a strength-linear Wick quadratic
produces a cubic-strength ordinary displacement after its scalar is removed. -/
theorem centered_quadratic_translate_smul {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {f : Amp} (hf : Amplitude f)
    (u : realFrameSpace) (b τ : ℝ) (v : H.E) :
    let Q := (A.form (shift f)).quadraticPart
    let Qb := (A.form (shift ((b : ℂ) • f))).quadraticPart
    let R := (Q.translated u).withoutScalar
    (Qb.translated (b ^ 2 • u)).withoutScalar.action S B τ v =
      S.M ((τ * b ^ 3) • R.drift 1) (Q.action S B (τ * b) v) := by
  let Q := (A.form (shift f)).quadraticPart
  let Qb := (A.form (shift ((b : ℂ) • f))).quadraticPart
  let R := (Q.translated u).withoutScalar
  let Rb := (Qb.translated (b ^ 2 • u)).withoutScalar
  have hB : Qb.B = b • Q.B := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    change (A.form (shift ((b : ℂ) • f))).B x y = b * (A.form (shift f)).B x y
    rw [shift_smul b hf]
    exact (A.moment_coeff b (shift f) x y).1
  have hLin : Rb.L = b ^ 3 • R.L := by
    ext w
    change (0 + (2 : ℝ) • Qb.B (b ^ 2 • u)) w = (b ^ 3 • (0 + (2 : ℝ) • Q.B u)) w
    simp only [hB, map_smul, smul_apply, zero_add, smul_eq_mul]
    ring
  have hDrift : Rb.drift τ = (τ * b ^ 3) • R.drift 1 := by
    have hRiesz : riesz Rb.L = b ^ 3 • riesz R.L :=
      (congrArg (@riesz realFrameSpace _ _ _) hLin).trans (riesz_smul R.L (b ^ 3))
    simp only [WickForm.drift, hRiesz, smul_smul]
    rw [show -τ * b ^ 3 = (τ * b ^ 3) * -1 by ring]
  change Rb.action S B τ v = _
  rw [Rb.action_split S B τ v, hDrift]
  have hScalar : Rb.r = 0 := rfl
  have hQuad : Rb.quadraticPart = Qb := rfl
  simp only [hScalar, Recognition.wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_smul, hQuad]
  rw [show Qb.action S B τ v = Q.action S B (τ * b) v from A.wick_quadratic_smul S B hf b τ v]

end QG.Boson.Shear
