import QG.Scalar.BlackHoles.Records.Release.OldRegisterGuardMask
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Scalar distance-cutoff kernels for the old-register radial filter. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap

namespace QG.Scalar.Records.OldRegister

/-- The even smooth distance cutoff with a plateau of radius one. -/
def distanceCutoff (x : ℝ) : ℝ := Real.smoothTransition ((4 - x ^ 2) / 3)

theorem distanceCutoff_smooth : ContDiff ℝ ∞ distanceCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem distanceCutoff_even : Function.Even distanceCutoff := by
  intro x
  simp [distanceCutoff]

theorem distanceCutoff_nonneg (x : ℝ) : 0 ≤ distanceCutoff x :=
  Real.smoothTransition.nonneg _

theorem distanceCutoff_le_one (x : ℝ) : distanceCutoff x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem distanceCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : distanceCutoff x = 1 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs, one_pow] at hsq
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem distanceCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : distanceCutoff x = 0 := by
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 2
  rw [sq_abs] at hsq
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private def distanceCutoffFrequency (ξ : ℝ) : ℂ := distanceCutoff (2 * Real.pi * ξ)

private theorem distanceCutoffFrequency_support : HasCompactSupport distanceCutoffFrequency := by
  apply (isCompact_closedBall (0 : ℝ) (1 / Real.pi)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra! h
  have habs : 2 ≤ |2 * Real.pi * ξ| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h' := (div_lt_iff₀ Real.pi_pos).mp h
    linarith only [h']
  exact hξ (by simp [distanceCutoffFrequency, distanceCutoff_eq_zero habs])

private def distanceCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  distanceCutoffFrequency_support.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      (distanceCutoff_smooth.comp (contDiff_const.mul contDiff_id)))

/-- The fixed Schwartz inverse transform of the rescaled scalar cutoff. -/
def distanceKernelBase : 𝓢(ℝ, ℂ) := 𝓕⁻ distanceCutoffSchwartz

theorem distanceKernelBase_inverse :
    (distanceKernelBase : ℝ → ℂ) = 𝓕⁻ (fun ξ : ℝ => (distanceCutoff (2 * Real.pi * ξ) : ℂ)) :=
  SchwartzMap.fourierInv_coe distanceCutoffSchwartz

private theorem distanceKernelBase_fourier (ξ : ℝ) :
    𝓕 (distanceKernelBase : ℝ → ℂ) ξ = distanceCutoffFrequency ξ := by
  rw [← SchwartzMap.fourier_coe, distanceKernelBase, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- The distance resolution in physical units. -/
def distanceScale (R : ℝ) : ℝ := R ^ (1.01 : ℝ)

theorem distanceScale_pos {R : ℝ} (hR : 0 < R) : 0 < distanceScale R :=
  Real.rpow_pos_of_pos hR _

/-- The full convolution kernel in momentum units, with the Fourier Jacobian. -/
def distanceKernel (R v : ℝ) : ℂ :=
  distanceScale R • distanceKernelBase (distanceScale R * v)

theorem distanceKernel_smooth (R : ℝ) : ContDiff ℝ ∞ (distanceKernel R) :=
  ((distanceKernelBase.smooth ⊤).comp (contDiff_const.mul contDiff_id)).const_smul _

theorem distanceKernel_integrable {R : ℝ} (hR : 0 < R) : Integrable (distanceKernel R) := by
  have hg : Integrable (distanceKernelBase : ℝ → ℂ) := distanceKernelBase.integrable
  exact Integrable.smul (distanceScale R) (hg.comp_mul_left' (distanceScale_pos hR).ne')

/-- Scaling identity in Mathlib's Fourier convention. -/
theorem distanceKernel_fourier {R : ℝ} (hR : 0 < R) (ξ : ℝ) :
    𝓕 (distanceKernel R) ξ = (distanceCutoff (2 * Real.pi * ξ / distanceScale R) : ℂ) := by
  let D := distanceScale R
  have hD : 0 < D := distanceScale_pos hR
  rw [← show distanceCutoffFrequency (ξ / D) =
    (distanceCutoff (2 * Real.pi * ξ / D) : ℂ) by unfold distanceCutoffFrequency; ring_nf]
  rw [← distanceKernelBase_fourier, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let f (v : ℝ) :=
    Complex.exp (↑(-2 * Real.pi * v * (ξ / D)) * Complex.I) • distanceKernelBase v
  calc
    _ = ∫ v : ℝ, D • f (D * v) := by
      apply integral_congr_ae
      filter_upwards [] with v
      unfold f distanceKernel
      change _ • (D • distanceKernelBase (D * v)) = _
      have ha : -2 * Real.pi * (D * v) * (ξ / D) = -2 * Real.pi * v * ξ := by
        field_simp [hD.ne']
      rw [ha, smul_comm]
    _ = ∫ v : ℝ, f v := by
      rw [integral_smul, Measure.integral_comp_mul_left f D, abs_of_pos (inv_pos.mpr hD),
        smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
    _ = _ := rfl

/-- The same kernel multiplied by a smooth momentum cutoff of radius one mesh. -/
def distanceKernelTruncated (R v : ℝ) : ℂ :=
  distanceCutoff (2 * v / Guard.mesh R) • distanceKernel R v

theorem distanceKernelTruncated_smooth (R : ℝ) :
    ContDiff ℝ ∞ (distanceKernelTruncated R) :=
  (distanceCutoff_smooth.comp ((contDiff_const.mul contDiff_id).div_const _)).smul
    (distanceKernel_smooth R)

private theorem distanceMesh_pos {R : ℝ} (hR : 0 < R) : 0 < Guard.mesh R :=
  Real.rpow_pos_of_pos hR _

private theorem distanceTruncation_abs {R : ℝ} (hR : 0 < R) (v : ℝ) :
    |2 * v / Guard.mesh R| = 2 * |v| / Guard.mesh R := by
  rw [abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    abs_of_pos (distanceMesh_pos hR)]

theorem distanceKernelTruncated_eq_full {R v : ℝ} (hR : 0 < R)
    (hv : |v| ≤ Guard.mesh R / 2) : distanceKernelTruncated R v = distanceKernel R v := by
  have h : |2 * v / Guard.mesh R| ≤ 1 := by
    rw [distanceTruncation_abs hR]
    exact (div_le_one (distanceMesh_pos hR)).mpr (by linarith only [hv])
  rw [distanceKernelTruncated, distanceCutoff_eq_one h, one_smul]

theorem distanceKernelTruncated_eq_zero {R v : ℝ} (hR : 0 < R)
    (hv : Guard.mesh R ≤ |v|) : distanceKernelTruncated R v = 0 := by
  have h : 2 ≤ |2 * v / Guard.mesh R| := by
    rw [distanceTruncation_abs hR, le_div_iff₀ (distanceMesh_pos hR)]
    linarith only [hv]
  rw [distanceKernelTruncated, distanceCutoff_eq_zero h, zero_smul]

theorem distanceKernelTruncated_support {R : ℝ} (hR : 0 < R) :
    tsupport (distanceKernelTruncated R) ⊆ Metric.closedBall 0 (Guard.mesh R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro v hv
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra! h
  exact hv (distanceKernelTruncated_eq_zero hR h.le)

theorem distanceKernelTruncated_compactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (distanceKernelTruncated R) :=
  (isCompact_closedBall (0 : ℝ) (Guard.mesh R)).of_isClosed_subset isClosed_closure
    (distanceKernelTruncated_support hR)

theorem distanceKernelTruncated_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (distanceKernelTruncated R) :=
  (distanceKernelTruncated_smooth R).continuous.integrable_of_hasCompactSupport
    (distanceKernelTruncated_compactSupport hR)

/-- The omitted `L¹` mass used to normalize the truncated filter. -/
def distanceKernelError (R : ℝ) : ℝ :=
  ∫ v : ℝ, ‖distanceKernel R v - distanceKernelTruncated R v‖

theorem distanceKernelError_nonneg (R : ℝ) : 0 ≤ distanceKernelError R :=
  integral_nonneg fun _ => norm_nonneg _

private theorem norm_distanceKernel_sub_truncated_le (R v : ℝ) :
    ‖distanceKernel R v - distanceKernelTruncated R v‖ ≤ ‖distanceKernel R v‖ := by
  have h : distanceKernel R v - distanceKernelTruncated R v =
      (1 - distanceCutoff (2 * v / Guard.mesh R)) • distanceKernel R v := by
    rw [sub_smul, one_smul, distanceKernelTruncated]
  rw [h, norm_smul, Real.norm_of_nonneg
    (sub_nonneg.mpr (distanceCutoff_le_one _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [distanceCutoff_nonneg (2 * v / Guard.mesh R)])

private def distanceKernelMoment (m : ℕ) : ℝ :=
  ∫ x : ℝ, ‖x‖ ^ m * ‖distanceKernelBase x‖

private theorem distanceKernelError_mul_le_moment {R : ℝ} (hR : 0 < R) (m : ℕ) :
    (distanceScale R * Guard.mesh R / 2)^m * distanceKernelError R ≤
      distanceKernelMoment m := by
  let D := distanceScale R
  let w := Guard.mesh R
  let c := (D * w / 2)^m
  let f (x : ℝ) := ‖x‖ ^ m * ‖distanceKernelBase x‖
  have hD : 0 < D := distanceScale_pos hR
  have hw : 0 < w := distanceMesh_pos hR
  have hc : 0 ≤ c := by positivity
  have hf : Integrable f := distanceKernelBase.integrable_pow_mul volume m
  have hg := ((distanceKernel_integrable hR).sub (distanceKernelTruncated_integrable hR)).norm
  have hpoint (v : ℝ) :
      c * ‖distanceKernel R v - distanceKernelTruncated R v‖ ≤ D * f (D * v) := by
    by_cases hv : |v| ≤ w / 2
    · rw [distanceKernelTruncated_eq_full hR hv, sub_self, norm_zero, mul_zero]
      exact mul_nonneg hD.le (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    · have hb : D * w / 2 ≤ ‖D * v‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hD]
        exact (mul_div_assoc D w 2).le.trans
          (mul_le_mul_of_nonneg_left (le_of_not_ge hv) hD.le)
      calc
        _ ≤ c * ‖distanceKernel R v‖ :=
          mul_le_mul_of_nonneg_left (norm_distanceKernel_sub_truncated_le R v) hc
        _ ≤ D * f (D * v) := by
          have hp : c ≤ ‖D * v‖^m := pow_le_pow_left₀ (by positivity) hb _
          change c * ‖D • distanceKernelBase (D * v)‖ ≤ D * f (D * v)
          rw [norm_smul, Real.norm_of_nonneg hD.le]
          unfold f
          calc
            _ ≤ ‖D * v‖^m * (D * ‖distanceKernelBase (D * v)‖) :=
              mul_le_mul_of_nonneg_right hp (by positivity)
            _ = _ := by ring
  calc
    _ = ∫ v : ℝ, c * ‖distanceKernel R v - distanceKernelTruncated R v‖ :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ v : ℝ, D * f (D * v) :=
      integral_mono (hg.const_mul c) ((hf.comp_mul_left' hD.ne').const_mul D) hpoint
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left f D, abs_of_pos (inv_pos.mpr hD),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
      rfl

/-- The truncated tail is smaller than every fixed inverse power of the scale. -/
theorem distanceKernelError_rapid (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, distanceKernelError R ≤ (R^n)⁻¹ := by
  let m : ℕ := 20 * (n + 1)
  let M := distanceKernelMoment m
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (M * (2:ℝ)^m)]
    with R hR hlarge
  have hscale : distanceScale R * Guard.mesh R = R ^ (0.05 : ℝ) := by
    rw [distanceScale, Guard.mesh, ← Real.rpow_add hR]
    norm_num
  have hpow : (R ^ (0.05 : ℝ))^m = R^(n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast]
    congr 1
    unfold m
    push_cast
    ring
  have hM : M ≤ R / (2:ℝ)^m := (le_div_iff₀ (by positivity)).mpr hlarge
  have hbound := distanceKernelError_mul_le_moment hR m
  rw [hscale, div_pow, hpow] at hbound
  rw [← one_div, le_div_iff₀ (pow_pos hR _)]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < R / (2:ℝ)^m)).mp
  calc
    _ = (R^(n + 1) / (2:ℝ)^m) * distanceKernelError R := by rw [pow_succ]; ring
    _ ≤ M := hbound
    _ ≤ _ := by simpa only [one_mul] using hM

end QG.Scalar.Records.OldRegister
