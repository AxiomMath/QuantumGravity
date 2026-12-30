import QG.Scalar.Fields.Returns.Closing.RareReturnWickDrift

/-! The exact translated shear drift and its dependence on the two labels. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private riesz riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants}

/-- The laboratory drift in the translated shear, at its signed physical time. -/
def idealImpulseDrift (A : Shear c) (e X : Amp) : Amp :=
  configuration (((A.form (shift e)).translated (shift X)).drift (-1/c.hbar))

private theorem idealImpulseDrift_linear (A : Shear c) (d u : realFrameSpace) :
    ((A.form d).translated u).L = (3 : ℝ) • A.A d d + (6 : ℝ) • A.A d u := by
  ext v
  change (A.form d).L v + 2 * (A.form d).B u v = 3 * A.A d d v + 6 * A.A d u v
  rw [A.form_L, A.form_B]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem idealImpulseDrift_sub (A : Shear c) (d u v : realFrameSpace) (τ : ℝ) :
    ((A.form d).translated u).drift τ - ((A.form d).translated v).drift τ =
      (-τ) • riesz (E := realFrameSpace) ((6 : ℝ) • A.A d (u-v)) := by
  have hDiff : ((A.form d).translated u).L - ((A.form d).translated v).L =
      (6 : ℝ) • A.A d (u-v) := by
    rw [idealImpulseDrift_linear, idealImpulseDrift_linear]
    ext w
    have hMap : A.A d (u-v) w = A.A d u w - A.A d v w :=
      DFunLike.congr_fun ((A.A d).map_sub u v) w
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hMap]
    ring
  let F : realFrameSpace →L[ℝ] ℝ := ((A.form d).translated u).L
  let G : realFrameSpace →L[ℝ] ℝ := ((A.form d).translated v).L
  let R := (InnerProductSpace.toDual ℝ realFrameSpace).symm
  have hEq : F-G = (6 : ℝ) • A.A d (u-v) := hDiff
  change (-τ) • R F - (-τ) • R G = (-τ) • R ((6 : ℝ) • A.A d (u-v))
  calc
    _ = (-τ) • (R F - R G) := (smul_sub _ _ _).symm
    _ = _ := congrArg ((-τ) • ·) ((R.map_sub F G).symm.trans (congrArg R hEq))

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous real rescaling of the incident and translating labels
rescales the translated drift quadratically, up to a.e. equality. -/
theorem idealImpulseDrift_real_smul (A : Shear c) {e X : Amp}
    (he : Amplitude e) (hX : Amplitude X) (t : ℝ) :
    idealImpulseDrift A (t • e) (t • X) =ᵐ[volume] t^2 • idealImpulseDrift A e X := by
  have hLinear (d u : realFrameSpace) : ((A.form (t • d)).translated (t • u)).L =
      t^2 • ((A.form d).translated u).L := by
    rw [idealImpulseDrift_linear, idealImpulseDrift_linear]
    ext v
    simp only [map_smul, smul_add, smul_apply, smul_eq_mul, add_apply]
    ring
  have hDrift (d u : realFrameSpace) :
      ((A.form (t • d)).translated (t • u)).drift (-1/c.hbar) =
        t^2 • ((A.form d).translated u).drift (-1/c.hbar) := by
    unfold WickForm.drift
    rw [hLinear, riesz_smul (E := realFrameSpace), smul_comm]
  unfold idealImpulseDrift
  rw [show shift (t • e) = t • shift e from shift_smul t he,
    show shift (t • X) = t • shift X from shift_smul t hX, hDrift]
  exact config_smul (t^2) _

end QG.Scalar.Dynamics.Radiation
