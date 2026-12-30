import QG.Approximation.FiniteNets.Projections

/-! The Fourier convention uses angular frequency and the factor (2π)^(-3/2). The loss is a
squared L² norm summed over all tensor entries and the scalar. -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace
namespace QG.Approximation
open ScalarModel

def angularScale : Space3 ≃L[ℝ] Space3 where
  toFun k := (2 * Real.pi)⁻¹ • k
  invFun k := (2 * Real.pi) • k
  left_inv _ := smul_inv_smul₀ (by positivity) _
  right_inv _ := inv_smul_smul₀ (by positivity) _
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def complexify (f : Test) : SchwartzMap Space3 ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM f

def frequency (f : Test) : SchwartzMap Space3 ℂ :=
  ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularScale (𝓕 (complexify f))

theorem transform_eq (f : Test) (k : Space3) :
    transform f k = ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) * 𝓕 (complexify f) (angularScale k) := by
  rw [transform, SchwartzMap.fourier_coe, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, real_inner_comm x]
  change Complex.exp _ * _ = Complex.exp
    (↑(-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ) * Complex.I) * ↑(f x)
  rw [real_inner_smul_right]
  have hp := Real.pi_pos
  rw [show -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x,k⟫_ℝ) = -⟪x,k⟫_ℝ from by field_simp]
  push_cast
  ring_nf

theorem frequency_apply (f : Test) (k : Space3) : frequency f k = transform f k := by
  rw [transform_eq]
  rfl

theorem transform_plancherel (f : Test) : (∫ k, ‖transform f k‖ ^ 2) = ∫ x, f x * f x := by
  let a := 2 * Real.pi
  have ha : 0 < a := by unfold a; positivity
  have he : (a ^ (-3/2 : ℝ)) ^ 2 * a ^ 3 = 1 := by
    rw [← Real.rpow_mul_natCast ha.le, show (-3/2 : ℝ) * ↑(2 : ℕ) = -↑(3 : ℕ) by norm_num,
      Real.rpow_neg ha.le, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  simp_rw [transform_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul]
  have hi := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space3)
    (fun k => ‖𝓕 (complexify f) k‖ ^ 2) ha.le
  change (a ^ (-3/2 : ℝ)) ^ 2 * (∫ k, ‖𝓕 (complexify f) (a⁻¹ • k)‖ ^ 2) = _
  rw [hi, smul_eq_mul, ← mul_assoc, finrank_euclideanSpace, Fintype.card_fin, he, one_mul,
    SchwartzMap.integral_norm_sq_fourier]
  simp [complexify, sq]

theorem transform_injective : Function.Injective (fun f : Test => transform f) := by
  intro f g h
  have he : 𝓕 (complexify f) = 𝓕 (complexify g) := by
    ext k
    have h' := congrFun h (angularScale.symm k)
    change transform f _ = transform g _ at h'
    rw [transform_eq, transform_eq, angularScale.apply_symm_apply] at h'
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) _).ne') h'
  have hc := congrArg (fun u : SchwartzMap Space3 ℂ => 𝓕⁻ u) he
  simp only [FourierTransform.fourierInv_fourier_eq] at hc
  ext x
  exact Complex.ofReal_injective (congrArg (fun u : SchwartzMap Space3 ℂ => u x) hc)

theorem moment_integrable (f : Test) (d : ℕ) :
    Integrable (fun k => (1 + ‖k‖) ^ d * ‖transform f k‖ ^ 2) := by
  simp_rw [← frequency_apply]
  let F := frequency f
  have h (x : Space3) := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (d,0)) (le_refl d) (le_refl 0) F x
  simp only [norm_iteratedFDeriv_zero] at h
  let C := (2:ℝ) ^ d * ((Finset.Iic (d,0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2 (E := Space3) (F := ℂ))) F
  refine (F.integrable.norm.const_mul C).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

def moment (d : ℕ) (f : Test) : ℝ :=
  ∫ k, (1 + ‖k‖) ^ d * ‖transform f k‖ ^ 2

def sliceMoment (d : ℕ) (v : Slice) : ℝ :=
  ∑ i : Component, moment d (component i v)

theorem moment_zero (v : Slice) : sliceMoment 0 v = ‖inL2 v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [inL2_apply, inner_test, sliceMoment, moment, pow_zero, one_mul, transform_plancherel]

theorem loss_eq {g s : ℕ} (B : Resolution g s) (v : Slice) :
    resolutionLoss B v = sliceMoment 4 (v - reconstruct B v) := by
  rw [sliceMoment, Fintype.sum_option, Fintype.sum_prod_type]
  rfl

theorem moment_interpolate (v : Slice) (t : ℝ) :
    2 * t * sliceMoment 4 v ≤ ‖inL2 v‖ ^ 2 + t ^ 2 * sliceMoment 8 v := by
  rw [← moment_zero]
  unfold sliceMoment
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold moment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (moment_integrable _ 0)
    ((moment_integrable _ 8).const_mul _)]
  apply integral_mono ((moment_integrable _ 4).const_mul _)
    ((moment_integrable _ 0).add ((moment_integrable _ 8).const_mul _))
  intro k
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg ((1 - t * (1 + ‖k‖) ^ 4) * ‖transform (component i v) k‖)]

end QG.Approximation
