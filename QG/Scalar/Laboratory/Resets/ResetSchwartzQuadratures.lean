import QG.Scalar.Laboratory.Resets.ResetCoordinateFourier
import QG.Scalar.Laboratory.Resets.PhaseDifferential

/-! Quadrature identities on the Schwartz domain of the actual reset chart. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace SchwartzMap FourierTransform LineDeriv ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Geometry.PriorGaussian

open private jacobian jacobian_pos from QG.Scalar.Geometry.Normalization.PriorGaussianLinearChange
open private resetShearPhase resetShearFactor_temperate from QG.Scalar.Laboratory.Resets.ResetCoordinateShear
open private resetExchangeScale from QG.Scalar.Laboratory.Resets.ResetCoordinateFourier

variable {n : ℕ}

/-- Multiplication by the coordinate along a real direction. -/
def resetPosition (v : Coord n) : 𝓢(Coord n, ℂ) →L[ℂ] 𝓢(Coord n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (inner ℝ · v)

theorem resetPosition_apply (v : Coord n) (f : 𝓢(Coord n, ℂ)) (x : Coord n) :
    resetPosition v f x = (⟪x, v⟫_ℝ : ℂ) * f x := by
  have ht : (fun y : Coord n => (⟪y, v⟫_ℝ : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp ((innerSL ℝ (E := Coord n)).flip v)).hasTemperateGrowth
  rw [resetPosition, SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]

private theorem configuration_apply (e : Coord n ≃L[ℝ] Coord n) (f : 𝓢(Coord n, ℂ))
    (x : Coord n) :
    resetConfigurationSchwartz e f x = (Real.sqrt (jacobian e) : ℂ) * f (e x) := rfl

theorem resetConfiguration_position (e : Coord n ≃L[ℝ] Coord n) (v : Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    resetPosition v (resetConfigurationSchwartz e f) =
      resetConfigurationSchwartz e (resetPosition (e.symm.toContinuousLinearMap.adjoint v) f) := by
  ext x
  simp only [configuration_apply, resetPosition_apply, ContinuousLinearMap.adjoint_inner_right]
  change (⟪x,v⟫_ℝ : ℂ) * ((Real.sqrt (jacobian e) : ℂ) * f (e x)) =
    (Real.sqrt (jacobian e) : ℂ) * ((⟪e.symm (e x),v⟫_ℝ : ℂ) * f (e x))
  rw [e.symm_apply_apply]
  ring

theorem resetConfiguration_derivative (e : Coord n ≃L[ℝ] Coord n) (v : Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    ∂_{v} (resetConfigurationSchwartz e f) =
      resetConfigurationSchwartz e (∂_{e v} f) := by
  simp only [resetConfigurationSchwartz, smul_apply, LineDeriv.lineDerivOp_smul,
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]

theorem resetConfigurationSchwartz_inverse (e : Coord n ≃L[ℝ] Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    resetConfigurationSchwartz e.symm (resetConfigurationSchwartz e f) = f := by
  ext x
  rw [configuration_apply, configuration_apply, e.apply_symm_apply, ← mul_assoc, ← Complex.ofReal_mul]
  have hd : jacobian e.symm = (jacobian e)⁻¹ := by
    simp [jacobian, LinearEquiv.det_coe_symm]
  rw [hd, ← Real.sqrt_mul (inv_nonneg.mpr (jacobian_pos e).le), inv_mul_cancel₀ (jacobian_pos e).ne',
    Real.sqrt_one, Complex.ofReal_one, one_mul]

theorem resetConfigurationSchwartz_inverse_toLp (e : Coord n ≃L[ℝ] Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    (resetConfigurationSchwartz e.symm f).toLp 2 volume = (linearChange e).symm (f.toLp 2 volume) := by
  apply (linearChange e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← resetConfigurationSchwartz_toLp]
  rw [show resetConfigurationSchwartz e (resetConfigurationSchwartz e.symm f) = f by
    simpa only [ContinuousLinearEquiv.symm_symm] using
      resetConfigurationSchwartz_inverse e.symm f]

private def shearFactor (h : ℝ) (M : Coord n →L[ℝ] Coord n) (x : Coord n) : ℂ :=
  Complex.exp (Complex.I * (resetShearPhase h M x : ℂ))

private theorem shear_apply (h : ℝ) (M : Coord n →L[ℝ] Coord n)
    (f : 𝓢(Coord n, ℂ)) (x : Coord n) :
    resetShearSchwartz h M f x = shearFactor h M x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (resetShearFactor_temperate h M) _ _

theorem resetShear_position (h : ℝ) (M : Coord n →L[ℝ] Coord n) (v : Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    resetPosition v (resetShearSchwartz h M f) = resetShearSchwartz h M (resetPosition v f) := by
  ext x
  simp only [resetPosition_apply, shear_apply]
  ring

private theorem shearPhase_fderiv {h : ℝ} (hh : h ≠ 0)
    (M : Coord n →L[ℝ] Coord n) (hM : M.adjoint = M) (x v : Coord n) :
    fderiv ℝ (resetShearPhase h M) x v = ⟪x, M v⟫_ℝ / h := by
  have hdiff := (M.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)
  have hdiv := hdiff.mul_const (2 * h)⁻¹
  rw [show resetShearPhase h M = (fun y => ⟪M y, y⟫_ℝ / (2 * h)) from rfl,
    div_eq_mul_inv (⟪x, M v⟫_ℝ), show (fun y => ⟪M y, y⟫_ℝ / (2 * h)) =
      (fun y => ⟪M y, y⟫_ℝ * (2 * h)⁻¹) by simp only [div_eq_mul_inv], (by simpa only [id_eq] using hdiv.fderiv :
        fderiv ℝ (fun y => ⟪M y, y⟫_ℝ * (2 * h)⁻¹) x = _)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    smul_apply, smul_eq_mul]
  have hs : ⟪M x, v⟫_ℝ = ⟪x, M v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hM]
  rw [hs, real_inner_comm (M v) x]
  field_simp
  ring

theorem resetShear_derivative {h : ℝ} (hh : h ≠ 0)
    (M : Coord n →L[ℝ] Coord n) (hM : M.adjoint = M) (v : Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    ∂_{v} (resetShearSchwartz h M f) =
      resetShearSchwartz h M (∂_{v} f + (Complex.I / (h : ℂ)) • resetPosition (M v) f) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, shear_apply, add_apply,
    smul_apply, smul_eq_mul, resetPosition_apply]
  have hp : DifferentiableAt ℝ (resetShearPhase h M) x := by
    change DifferentiableAt ℝ (fun y : Coord n => ⟪M y, y⟫_ℝ / (2 * h)) x
    have hx : DifferentiableAt ℝ (fun y : Coord n => ⟪M y, y⟫_ℝ) x := by
      simpa only [id_eq] using (M.differentiableAt.inner ℝ differentiableAt_id)
    simpa only [div_eq_mul_inv] using hx.mul_const ((2 * h)⁻¹)
  have hg : HasFDerivAt (fun y => Complex.I * (resetShearPhase h M y : ℂ))
      (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ (resetShearPhase h M) x)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hp.hasFDerivAt).const_mul _
  have hc : HasFDerivAt (shearFactor h M) _ x := hg.cexp
  rw [show (resetShearSchwartz h M f : Coord n → ℂ) = shearFactor h M * (f : Coord n → ℂ) by
    funext y
    exact shear_apply h M f y]
  have hs : DifferentiableAt ℝ (shearFactor h M) x := hc.differentiableAt
  rw [fderiv_mul hs (f.differentiable x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hcalc : fderiv ℝ (shearFactor h M) x v =
      shearFactor h M x * (Complex.I * (↑(fderiv ℝ (resetShearPhase h M) x v) : ℂ)) := by
    rw [hc.fderiv]
    rfl
  rw [hcalc, shearPhase_fderiv hh M hM x v, Complex.ofReal_div]
  ring

theorem resetShearSchwartz_inverse (h : ℝ) (M : Coord n →L[ℝ] Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    resetShearSchwartz h (-M) (resetShearSchwartz h M f) = f := by
  ext x
  simp only [shear_apply, shearFactor, resetShearPhase, neg_apply,
    inner_neg_left, neg_div, Complex.ofReal_neg, mul_neg, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

theorem resetShearSchwartz_inverse_toLp (h : ℝ) (M : Coord n →L[ℝ] Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    (resetShearSchwartz h (-M) f).toLp 2 volume = (quadraticPhase h M).symm (f.toLp 2 volume) := by
  apply (quadraticPhase h M).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← resetShearSchwartz_toLp]
  rw [show resetShearSchwartz h M (resetShearSchwartz h (-M) f) = f by
    simpa only [neg_neg] using resetShearSchwartz_inverse h (-M) f]

end QG.Scalar.Laboratory
