
import QG.Scalar.Laboratory.Resets.PhaseDifferential

/-! The first lowering cost of a finite coordinate momentum displacement. -/

noncomputable section
open MeasureTheory
open scoped Classical ContDiff InnerProductSpace LineDeriv

namespace QG.Scalar.Laboratory
open ScalarModel Boson Oscillator Approximation
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private dir Q_apply schwartzLower from QG.Scalar.Laboratory.Resets.SchwartzNumberForm

variable {n : ℕ}

private def momentumFactor (p x : Coord n) : ℂ := cis ⟪p,x⟫_ℝ

private theorem momentumFactor_temperate (p : Coord n) : (momentumFactor p).HasTemperateGrowth := by
  convert Complex.hasTemperateGrowth_exp_mul_I.comp ((innerSL ℝ p).hasTemperateGrowth) using 1
  funext x
  exact congrArg Complex.exp (mul_comm _ _)

private theorem momentumFactor_derivative (p x : Coord n) (i : Fin n) :
    fderiv ℝ (momentumFactor p) x (dir i) = Complex.I * (p i : ℂ) * momentumFactor p x := by
  rw [← ((momentumFactor_temperate p).1.differentiable (by simp) x).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  have h : HasDerivAt (fun t : ℝ => ⟪p,x + t • dir i⟫_ℝ) (p i) 0 := by
    simp only [inner_add_right, real_inner_smul_right, dir, EuclideanSpace.inner_single_right, one_mul]
    simpa only [RCLike.star_def, RCLike.conj_to_real, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (p i)).const_add ⟪p,x⟫_ℝ
  unfold HasLineDerivAt momentumFactor cis
  simpa only [zero_smul, add_zero, mul_comm (Complex.exp _)] using
    (h.ofReal_comp.const_mul Complex.I).cexp

/-- The momentum-only Weyl displacement acts on the coordinate Schwartz core. -/
def momentumWeylSchwartz (p : Coord n) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (momentumFactor p) f

private theorem momentumWeylSchwartz_apply (p : Coord n) (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    momentumWeylSchwartz p f x = momentumFactor p x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (momentumFactor_temperate p) f x

theorem momentumWeylSchwartz_toLp (p : Coord n) (f : SchwartzMap (Coord n) ℂ) :
    coordL2 (momentumWeylSchwartz p f) = weylCoord 1 0 p (coordL2 f) := by
  apply Lp.ext
  filter_upwards [(momentumWeylSchwartz p f).coeFn_toLp 2 volume, f.coeFn_toLp 2 volume,
    weylCoord_apply 1 (0 : Coord n) p (coordL2 f)] with x hg hf hW
  rw [hg, momentumWeylSchwartz_apply, hW]
  simp only [smul_zero, sub_zero, div_one, hf]
  rfl

/-- Lowering after a momentum-only displacement adds exactly the constant
oscillator-scaled momentum component. -/
theorem momentumWeylSchwartz_lower (p : Coord n) (f : SchwartzMap (Coord n) ℂ) (i : Fin n) :
    normalizedLower i (momentumWeylSchwartz p f) =
      weylCoord 1 0 p (normalizedLower i f) +
        ((scale 1 : ℂ) * Complex.I * (p i : ℂ)) • weylCoord 1 0 p (coordL2 f) := by
  have h : coordinateLowerSchwartz i (momentumWeylSchwartz p f) =
      momentumWeylSchwartz p (coordinateLowerSchwartz i f) +
        ((scale 1 : ℂ) * Complex.I * (p i : ℂ)) • momentumWeylSchwartz p f := by
    ext x
    simp only [momentumWeylSchwartz_apply, coordinateLowerSchwartz,
      smul_apply, smul_eq_mul, schwartzLower, add_apply, Q_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfun : (momentumWeylSchwartz p f : Coord n → ℂ) = momentumFactor p * (f : Coord n → ℂ) :=
      funext (momentumWeylSchwartz_apply p f)
    rw [hfun, fderiv_mul ((momentumFactor_temperate p).1.differentiable (by simp) x) (f.differentiable x)]
    simp only [add_apply, smul_apply, smul_eq_mul, momentumFactor_derivative]
    ring
  let T := SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume
  have hg := congrArg T h
  simp only [map_add, map_smul] at hg
  change coordL2 (coordinateLowerSchwartz i (momentumWeylSchwartz p f)) =
    coordL2 (momentumWeylSchwartz p (coordinateLowerSchwartz i f)) +
      _ • coordL2 (momentumWeylSchwartz p f) at hg
  change (show Osc n from normalizedLower i (momentumWeylSchwartz p f)) =
    weylCoord 1 0 p (normalizedLower i f) +
      ((scale 1 : ℂ) * Complex.I * (p i : ℂ)) • weylCoord 1 0 p (coordL2 f)
  simpa only [coordinateLowerSchwartz_toLp, momentumWeylSchwartz_toLp] using hg

end QG.Scalar.Laboratory
