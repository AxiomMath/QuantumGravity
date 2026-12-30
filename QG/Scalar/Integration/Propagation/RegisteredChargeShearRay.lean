import QG.Scalar.Integration.Calibration.CutWeylEnergyPolynomial

/-! The ordinary cut-Weyl label along a real affine amplitude ray. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false

variable {c : Constants}

/-- The full coherent drift in the ordinary cut-Weyl label. -/
def chargeDrift (E : Shear c) (v : Amp) : Amp :=
  configuration ((E.form (shift v)).drift (-1 / c.hbar))

/-- The linear coefficient of the ordinary cut-Weyl label at `g` in direction `v`. -/
def chargeTangent (E : Shear c) (g v : Amp) : Amp :=
  v + (chargeDrift E (g + v) - chargeDrift E g - chargeDrift E v)

theorem chargeDrift_valid (E : Shear c) (v : Amp) : Amplitude (chargeDrift E v) :=
  config_valid _

theorem chargeTangent_valid (E : Shear c) (g : Amp) {v : Amp} (hv : Amplitude v) :
    Amplitude (chargeTangent E g v) :=
  amplitude_add hv
    (amplitude_sub (amplitude_sub (chargeDrift_valid E (g + v)) (chargeDrift_valid E g))
      (chargeDrift_valid E v))

theorem cutWeylOrdinaryLabel_valid (E : Shear c) {g : Amp} (hg : Amplitude g) :
    Amplitude (cutWeylOrdinaryLabel E g) :=
  amplitude_add hg (chargeDrift_valid E g)

private theorem wickDrift_ray (E : Shear c) (u w : realFrameSpace) (t : ℝ) :
    let D := fun x => (E.form x).drift (-1 / c.hbar)
    D (u + t • w) = D u + t • (D (u + w) - D u - D w) + t ^ 2 • D w := by
  dsimp only
  apply ext_inner_right ℝ
  intro z
  have hPair (x : realFrameSpace) :
      ⟪(E.form x).drift (-1 / c.hbar), z⟫_ℝ = -(-1 / c.hbar) * (3 * E.A x x z) := by
    calc
      _ = -(-1 / c.hbar) * ⟪riesz (E.form x).L, z⟫_ℝ := real_inner_smul_left _ _ _
      _ = _ := congrArg (-(-1 / c.hbar) * ·) ((riesz_apply _ z).trans (E.form_L x z))
  have hSmul (r : ℝ) (x : realFrameSpace) : ⟪r • x, z⟫_ℝ = r * ⟪x, z⟫_ℝ :=
    real_inner_smul_left x z r
  simp only [inner_add_left, hSmul, inner_sub_left, hPair, map_add, add_apply,
    map_smul, smul_apply, smul_eq_mul]
  ring

private theorem configuration_sub (u w : realFrameSpace) :
    configuration (u - w) =ᵐ[volume] configuration u - configuration w := by
  have h := (config_add (u - w) w).symm.sub
    (EventuallyEq.rfl : configuration w =ᵐ[volume] configuration w)
  simpa only [sub_add_cancel, add_sub_cancel_right] using h

/-- The ordinary cut-Weyl label is quadratic along every valid real affine ray. -/
theorem cutWeylOrdinaryLabel_ray (E : Shear c) {g v : Amp}
    (hg : Amplitude g) (hv : Amplitude v) (t : ℝ) :
    cutWeylOrdinaryLabel E (g + t • v) =ᵐ[volume]
      cutWeylOrdinaryLabel E g + t • chargeTangent E g v + t ^ 2 • chargeDrift E v := by
  let D := fun x => (E.form x).drift (-1 / c.hbar)
  let u := shift g
  let w := shift v
  let p := D (u + w) - D u - D w
  have hShift : shift (g + t • v) = u + t • w := by
    change shift (g + (t : ℂ) • v) = _
    rw [shift_add hg (amplitude_smul _ hv), shift_smul t hv]
  have hp : configuration p =ᵐ[volume]
      chargeDrift E (g + v) - chargeDrift E g - chargeDrift E v := by
    unfold chargeDrift
    rw [shift_add hg hv]
    exact (configuration_sub _ _).trans ((configuration_sub _ _).sub EventuallyEq.rfl)
  have h₁ : configuration (t • p) =ᵐ[volume]
      t • (chargeDrift E (g + v) - chargeDrift E g - chargeDrift E v) :=
    (config_smul t p).trans (hp.const_smul (t : ℂ))
  have h₂ : configuration (t ^ 2 • D w) =ᵐ[volume] t ^ 2 • chargeDrift E v :=
    config_smul (t ^ 2) (D w)
  have hDrift : chargeDrift E (g + t • v) =ᵐ[volume]
      chargeDrift E g + t • (chargeDrift E (g + v) - chargeDrift E g - chargeDrift E v) +
        t ^ 2 • chargeDrift E v := by
    change configuration (D (shift (g + t • v))) =ᵐ[volume] _
    have hRay : D (u + t • w) = D u + t • p + t ^ 2 • D w := wickDrift_ray E u w t
    rw [hShift, hRay]
    exact (config_add _ _).trans
      (((config_add _ _).trans (EventuallyEq.rfl.add h₁)).add h₂)
  change g + t • v + chargeDrift E (g + t • v) =ᵐ[volume] _
  refine (EventuallyEq.rfl.add hDrift).trans (EventuallyEq.of_eq ?_)
  change _ = g + chargeDrift E g + t • chargeTangent E g v + t ^ 2 • chargeDrift E v
  simp only [chargeTangent, smul_add]
  abel

theorem cutWeylOrdinaryLabel_ray_valid (E : Shear c) {g v : Amp}
    (hg : Amplitude g) (hv : Amplitude v) (t : ℝ) :
    Amplitude (cutWeylOrdinaryLabel E g + t • chargeTangent E g v +
      t ^ 2 • chargeDrift E v) :=
  amplitude_add
    (amplitude_add (cutWeylOrdinaryLabel_valid E hg)
      (amplitude_smul (t : ℂ) (chargeTangent_valid E g hv)))
    (amplitude_smul ((t ^ 2 : ℝ) : ℂ) (chargeDrift_valid E v))

end QG.Scalar.Integration.RegisteredQuiet
