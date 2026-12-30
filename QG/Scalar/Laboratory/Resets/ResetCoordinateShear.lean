import QG.Scalar.Geometry.Normalization.PriorGaussianChirp
import QG.Scalar.Geometry.Normalization.PriorGaussianLinearChange
import QG.Oscillator.Schwartz

/-! The finite coordinate changes used by the reset preserve the Schwartz core. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Geometry.PriorGaussian

open private jacobian quasiMeasurePreserving_change from QG.Scalar.Geometry.Normalization.PriorGaussianLinearChange

variable {n : ℕ}

private def resetShearPhase (h : ℝ) (M : Coord n →L[ℝ] Coord n) (x : Coord n) : ℝ :=
  ⟪M x, x⟫_ℝ / (2 * h)

private theorem resetShearPhase_measurable (h : ℝ) (M : Coord n →L[ℝ] Coord n) :
    Measurable (resetShearPhase h M) :=
  (M.continuous.inner continuous_id).measurable.div_const _

/-- Conjugation by the existing quadratic phase subtracts the symmetric
momentum correction, with the same midpoint. -/
theorem resetCoordinateShear_weyl (h : ℝ) (M : Coord n →L[ℝ] Coord n)
    (hM : M.adjoint = M) (q p : Coord n) (v : Osc n) :
    (quadraticPhase h M).symm (weylCoord h q p (quadraticPhase h M v)) =
      weylCoord h q (p - M q) v := by
  apply (quadraticPhase h M).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hsym (x y : Coord n) : ⟪M x,y⟫_ℝ = ⟪x,M y⟫_ℝ := by
    simpa only [hM] using (M.adjoint_inner_right x y).symm
  simpa only [sub_add_cancel] using (quadraticPhase_weylCoord h M hsym q (p - M q) v).symm

private theorem resetShearPhase_temperate (h : ℝ) (M : Coord n →L[ℝ] Coord n) :
    (resetShearPhase h M).HasTemperateGrowth := by
  have hcoord (i : Fin n) : (fun x : Coord n => x i).HasTemperateGrowth := by
    simpa only [EuclideanSpace.basisFun_inner] using
      Function.hasTemperateGrowth_inner_right ((EuclideanSpace.basisFun (Fin n) ℝ) i)
  have hsum : (fun x : Coord n => ∑ i, M x i * x i).HasTemperateGrowth :=
    Function.HasTemperateGrowth.sum fun i _ =>
      ((hcoord i).comp M.hasTemperateGrowth).mul (hcoord i)
  have hf := hsum.mul (Function.HasTemperateGrowth.const (E := Coord n) ((2 * h)⁻¹))
  convert hf using 1
  funext x
  simp [resetShearPhase, PiLp.inner_apply, div_eq_mul_inv, mul_comm]

private theorem resetShearFactor_temperate (h : ℝ) (M : Coord n →L[ℝ] Coord n) :
    (fun x => Complex.exp (Complex.I * (resetShearPhase h M x : ℂ))).HasTemperateGrowth := by
  convert Complex.hasTemperateGrowth_exp_mul_I.comp (resetShearPhase_temperate h M) using 1
  funext x
  exact congrArg Complex.exp (mul_comm _ _)

/-- The quadratic phase acts continuously on the coordinate Schwartz core. -/
def resetShearSchwartz (h : ℝ) (M : Coord n →L[ℝ] Coord n) :
    SchwartzMap (Coord n) ℂ →L[ℂ] SchwartzMap (Coord n) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x => Complex.exp (Complex.I * (resetShearPhase h M x : ℂ)))

theorem resetShearSchwartz_toLp (h : ℝ) (M : Coord n →L[ℝ] Coord n)
    (v : SchwartzMap (Coord n) ℂ) :
    (resetShearSchwartz h M v).toLp 2 volume = quadraticPhase h M (v.toLp 2 volume) := by
  apply Lp.ext
  unfold quadraticPhase
  filter_upwards [SchwartzMap.coeFn_toLp (resetShearSchwartz h M v) 2 volume,
    SchwartzMap.coeFn_toLp v 2 volume,
    modulation_apply _ (resetShearPhase_measurable h M) (v.toLp 2 volume)] with x hs hv hm
  change ((resetShearSchwartz h M v).toLp 2 volume : Osc n) x =
    modulation (resetShearPhase h M) (resetShearPhase_measurable h M) (v.toLp 2 volume) x
  rw [hs, hm, hv]
  exact SchwartzMap.smulLeftCLM_apply_apply (resetShearFactor_temperate h M) v x

/-- The same Jacobian-normalized linear change of coordinates acts
continuously on the Schwartz core. -/
def resetConfigurationSchwartz (e : Coord n ≃L[ℝ] Coord n) :
    SchwartzMap (Coord n) ℂ →L[ℂ] SchwartzMap (Coord n) ℂ :=
  (Real.sqrt (jacobian e) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e

theorem resetConfigurationSchwartz_toLp (e : Coord n ≃L[ℝ] Coord n)
    (v : SchwartzMap (Coord n) ℂ) :
    (resetConfigurationSchwartz e v).toLp 2 volume = linearChange e (v.toLp 2 volume) := by
  apply Lp.ext
  have hv := (quasiMeasurePreserving_change e).ae (SchwartzMap.coeFn_toLp v 2 volume)
  filter_upwards [SchwartzMap.coeFn_toLp (resetConfigurationSchwartz e v) 2 volume,
    hv, linearChange_apply e (v.toLp 2 volume)] with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  rfl

end QG.Scalar.Laboratory
