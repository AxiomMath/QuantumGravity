import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardWindow

/-! The normalized scalar window on the physical registered line. -/

noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH ScalarModel.Null Canonical.ReleasedColumn
open QG.Scalar.Binding.PressureHardWindow (transform window transformedSeed transformedSeed_apply transform_square
  transform_window)
open private cis_norm cis_continuous from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardWindow

set_option autoImplicit false

/-- The hard window at the original label, with the restored shear phase. -/
def lineWindow (g : 𝓢(ℝ, ℝ)) (b : ℝ) (q : Front.Fine) (d η : ℝ) : ℂ :=
  cis (b*d^2/2) * transform (window g (K q.1)) (d-η)

private theorem lineWindow_width_pos (q : Front.Fine) : 0 < K q.1 := by
  unfold K r
  positivity

theorem lineWindow_measurable (g : 𝓢(ℝ, ℝ)) (b : ℝ) :
    Measurable (fun p : JointIndex => lineWindow g b p.1 p.2.1 p.2.2.1) := by
  have hd : Measurable (fun p : JointIndex => p.2.1) := measurable_snd.fst
  have hη : Measurable (fun p : JointIndex => p.2.2.1) := measurable_snd.snd.fst
  have hw : Measurable (fun p : JointIndex => K p.1.1) :=
    (measurable_of_countable (fun j : ℕ => Real.sqrt (r j))).comp measurable_fst.fst.fst
  have hPhase : Measurable (fun p : JointIndex => cis (b*p.2.1^2/2)) :=
    cis_continuous.measurable.comp ((measurable_const.mul (hd.pow_const 2)).div_const 2)
  have hForm : (fun p : JointIndex => lineWindow g b p.1 p.2.1 p.2.2.1) =
      fun p => cis (b*p.2.1^2/2) * (Real.sqrt (K p.1.1) •
        transformedSeed g (K p.1.1 * (p.2.1 - p.2.2.1))) := by
    funext p
    rw [lineWindow, transform_window g (lineWindow_width_pos p.1), transformedSeed_apply]
  rw [hForm]
  exact hPhase.mul ((Real.continuous_sqrt.measurable.comp hw).smul
    ((transformedSeed g).continuous.measurable.comp (hw.mul (hd.sub hη))))

theorem lineWindow_mass (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1)
    (b : ℝ) (q : Front.Fine) (η : ℝ) :
    (∫⁻ d : ℝ, ‖lineWindow g b q d η‖ₑ ^ 2) = 1 := by
  let w := K q.1
  let F (z : ℝ) := ‖transform g z‖ ^ 2
  have hw : 0 < w := lineWindow_width_pos q
  have hF : Integrable F := by
    have h := (transformedSeed g).memLp 2 volume
    simpa only [F, transformedSeed_apply] using
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hScaled : Integrable (fun z => w * F (w*z)) :=
    (hF.comp_mul_left' hw.ne').const_mul w
  have hNorm (d : ℝ) : ‖lineWindow g b q d η‖ₑ ^ 2 =
      ENNReal.ofReal (w * F (w*(d-η))) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), lineWindow,
      transform_window g hw, norm_mul, cis_norm, one_mul, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw.le]
  simp_rw [hNorm, sub_eq_add_neg]
  rw [lintegral_add_right_eq_self (fun z : ℝ => ENNReal.ofReal (w * F (w*z))) (-η),
    ← ofReal_integral_eq_lintegral_ofReal hScaled
      (ae_of_all _ fun z => mul_nonneg hw.le (sq_nonneg ‖transform g (w*z)‖)),
    integral_const_mul, Measure.integral_comp_mul_left F,
    abs_of_nonneg (inv_nonneg.mpr hw.le), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hw.ne', one_mul]
  change ENNReal.ofReal (∫ z, ‖transform g z‖ ^ 2) = 1
  rw [transform_square, hg, ENNReal.ofReal_one]

end QG.Scalar.Integration.RegisteredClockBlocks
