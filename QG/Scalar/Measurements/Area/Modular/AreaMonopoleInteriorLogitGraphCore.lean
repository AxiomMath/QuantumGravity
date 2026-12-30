import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitFourier
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A compact-profile core in the exact scalar logit Tomita graph measure. -/

noncomputable section

open Filter FourierTransform MeasureTheory QG.ScalarModel QG.ScalarModel.Null Set
open scoped ContDiff FourierTransform SchwartzMap Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

/-- Density of the sum of the two scalar one-particle norms in the graph. -/
def areaMonopoleLogitGraphWeight (c : Constants) (p : ℝ) : ℝ :=
  areaMonopoleLogitWeight c p + areaMonopoleLogitWeight c (-p)

theorem areaMonopoleLogitGraphWeight_pos (c : Constants) (p : ℝ) :
    0 < areaMonopoleLogitGraphWeight c p :=
  add_pos (areaMonopoleLogitWeight_pos c p) (areaMonopoleLogitWeight_pos c (-p))

theorem areaMonopoleLogitGraphWeight_even (c : Constants) (p : ℝ) :
    areaMonopoleLogitGraphWeight c (-p) = areaMonopoleLogitGraphWeight c p := by
  simp only [areaMonopoleLogitGraphWeight, neg_neg, add_comm]

theorem areaMonopoleLogitGraphWeight_continuous (c : Constants) :
    Continuous (areaMonopoleLogitGraphWeight c) :=
  (areaMonopoleLogitWeight_continuous c).add
    ((areaMonopoleLogitWeight_continuous c).comp continuous_neg)

private def graphBound (c : Constants) : ℝ :=
  2 * (1 + ∫ x, ‖areaLogitKernelDecay x‖) / (Real.pi * c.hbar)

private theorem graphBound_pos (c : Constants) : 0 < graphBound c := by
  have h : 0 ≤ ∫ x, ‖areaLogitKernelDecay x‖ := integral_nonneg fun _ => norm_nonneg _
  have := c.quantum
  unfold graphBound
  positivity

private theorem multiplier_le (p : ℝ) :
    areaLogitKernelMultiplier p ≤ ∫ x, ‖areaLogitKernelDecay x‖ := by
  unfold areaLogitKernelMultiplier
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [cis, Complex.norm_exp, mul_comm Complex.I, Complex.mul_re]

private theorem graphWeight_le (c : Constants) (p : ℝ) :
    areaMonopoleLogitGraphWeight c p ≤ graphBound c * (1 + p^2) := by
  have hd : 0 < Real.pi * c.hbar := mul_pos Real.pi_pos c.quantum
  have hM : 0 ≤ ∫ x, ‖areaLogitKernelDecay x‖ := integral_nonneg fun _ => norm_nonneg _
  unfold areaMonopoleLogitGraphWeight graphBound
  rw [areaMonopoleLogitWeight_eq_kernel, areaMonopoleLogitWeight_eq_kernel, neg_sq]
  rw [← add_assoc, add_right_comm _ (p / c.hbar), add_assoc _ (p / c.hbar),
    ← add_div, neg_div, add_neg_cancel, add_zero,
    div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hd).2
  have h₁ := mul_le_mul_of_nonneg_left (multiplier_le p) (sq_nonneg p)
  have h₂ := mul_le_mul_of_nonneg_left (multiplier_le (-p)) (sq_nonneg p)
  nlinarith [sq_nonneg p]

/-- The exact angular-frequency graph measure. -/
def areaMonopoleLogitGraphMeasure (c : Constants) : Measure ℝ :=
  volume.withDensity (fun p => ENNReal.ofReal (areaMonopoleLogitGraphWeight c p))

private theorem graphDensity_measurable (c : Constants) :
    Measurable (fun p => ENNReal.ofReal (areaMonopoleLogitGraphWeight c p)) :=
  (areaMonopoleLogitGraphWeight_continuous c).measurable.ennreal_ofReal

instance (c : Constants) : IsFiniteMeasureOnCompacts (areaMonopoleLogitGraphMeasure c) where
  lt_top_of_isCompact := by
    intro K hK
    rw [areaMonopoleLogitGraphMeasure, withDensity_apply _ hK.measurableSet]
    exact setLIntegral_lt_top_of_isCompact hK.measure_lt_top.ne hK
      (continuous_real_toNNReal.comp (areaMonopoleLogitGraphWeight_continuous c))

private theorem graphMemLp_iff (c : Constants) {v : ℝ → ℂ} (hv : Continuous v) :
    MemLp v 2 (areaMonopoleLogitGraphMeasure c) ↔
    Integrable (fun p => areaMonopoleLogitGraphWeight c p * ‖v p‖^2) := by
  rw [memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable, areaMonopoleLogitGraphMeasure,
    integrable_withDensity_iff_integrable_smul' (graphDensity_measurable c) (by simp)]
  simp only [ENNReal.toReal_ofReal (areaMonopoleLogitGraphWeight_pos c _).le, smul_eq_mul]

private theorem lp_sq {μ : Measure ℝ} {v : ℝ → ℂ} (hv : MemLp v 2 μ) :
    ‖hv.toLp v‖^2 = ∫ p, ‖v p‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  have he : (fun p => ⟪hv.toLp v p, hv.toLp v p⟫_ℂ) =ᵐ[μ]
      (fun p => ((‖v p‖^2 : ℝ) : ℂ)) := by
    filter_upwards [hv.coeFn_toLp] with p hp
    rw [hp, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  rw [integral_congr_ae he, integral_complex_ofReal]
  rfl

private theorem graphLp_sq (c : Constants) {v : ℝ → ℂ}
    (hv : MemLp v 2 (areaMonopoleLogitGraphMeasure c)) :
    ‖hv.toLp v‖^2 = ∫ p, areaMonopoleLogitGraphWeight c p * ‖v p‖^2 := by
  rw [lp_sq, areaMonopoleLogitGraphMeasure,
    integral_withDensity_eq_integral_toReal_smul (graphDensity_measurable c) (by simp)]
  simp only [ENNReal.toReal_ofReal (areaMonopoleLogitGraphWeight_pos c _).le, smul_eq_mul]

private abbrev scale : ℝ := 2 * Real.pi

private theorem scale_pos : 0 < scale := mul_pos two_pos Real.pi_pos

/-- The angular Fourier convention extended to complex profiles. -/
def areaMonopoleLogitTransform (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  𝓕 f (p / scale) / (Real.sqrt scale : ℂ)

open private areaFourierProfile areaFourierProfile_scale from
  QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitFourier in
theorem areaMonopoleLogitTransform_ofReal {f : ℝ → ℝ} (hf : Integrable f) (p : ℝ) :
    areaMonopoleLogitTransform (fun x => (f x : ℂ)) p = transform1 f p := by
  change 𝓕 (areaFourierProfile f) (p / scale) / (Real.sqrt scale : ℂ) = _
  rw [areaFourierProfile_scale hf]
  have hp : scale * (p / scale) = p := by field_simp [scale_pos.ne']
  rw [hp, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 scale_pos).ne')]

private theorem angular_norm_sq (F : 𝓢(ℝ, ℂ)) (p : ℝ) :
    ‖areaMonopoleLogitTransform F p‖^2 = ‖(𝓕 F : 𝓢(ℝ, ℂ)) (p / scale)‖^2 / scale := by
  rw [areaMonopoleLogitTransform, norm_div, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt scale_pos.le]
  rfl

private theorem angular_sq_integrable (F : 𝓢(ℝ, ℂ)) :
    Integrable (fun p => ‖areaMonopoleLogitTransform F p‖^2) := by
  have h := (memLp_two_iff_integrable_sq_norm (𝓕 F : 𝓢(ℝ, ℂ)).continuous.aestronglyMeasurable).1
    ((𝓕 F : 𝓢(ℝ, ℂ)).memLp 2)
  simp_rw [angular_norm_sq, div_eq_mul_inv]
  exact (h.comp_mul_right' (inv_ne_zero scale_pos.ne')).mul_const _

private theorem angular_plancherel (F : 𝓢(ℝ, ℂ)) :
    (∫ p, ‖areaMonopoleLogitTransform F p‖^2) = ∫ x, ‖F x‖^2 := by
  simp_rw [angular_norm_sq, div_eq_mul_inv]
  rw [integral_mul_const, ← div_eq_mul_inv,
    Measure.integral_comp_mul_right (fun p => ‖(𝓕 F : 𝓢(ℝ, ℂ)) p‖^2), inv_inv, abs_of_pos scale_pos, smul_eq_mul, mul_div_cancel_left₀ _ scale_pos.ne',
    SchwartzMap.integral_norm_sq_fourier]

private theorem angular_derivative (F : 𝓢(ℝ, ℂ)) (p : ℝ) :
    areaMonopoleLogitTransform (SchwartzMap.derivCLM ℂ ℂ F) p =
      (p : ℂ) * Complex.I * areaMonopoleLogitTransform F p := by
  have hd : ((SchwartzMap.derivCLM ℂ ℂ F : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv F :=
    funext (SchwartzMap.derivCLM_apply ℂ F)
  have h := congrFun (Real.fourier_deriv F.integrable F.differentiable
    (hd ▸ (SchwartzMap.derivCLM ℂ ℂ F).integrable)) (p / scale)
  unfold areaMonopoleLogitTransform
  rw [hd, h, smul_eq_mul]
  have hp : (2 * Real.pi : ℂ) * ((p / scale : ℝ) : ℂ) = (p : ℂ) := by
    exact_mod_cast (show scale * (p / scale) = p by field_simp [scale_pos.ne'])
  rw [mul_right_comm _ Complex.I, hp, mul_div_assoc]

private theorem angular_derivative_sq (F : 𝓢(ℝ, ℂ)) (p : ℝ) :
    p^2 * ‖areaMonopoleLogitTransform F p‖^2 =
      ‖areaMonopoleLogitTransform (SchwartzMap.derivCLM ℂ ℂ F) p‖^2 := by
  rw [angular_derivative, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem angular_sq_bound_integrable (F : 𝓢(ℝ, ℂ)) :
    Integrable (fun p => (1 + p^2) * ‖areaMonopoleLogitTransform F p‖^2) := by
  simp_rw [add_mul, one_mul, angular_derivative_sq]
  exact (angular_sq_integrable F).add (angular_sq_integrable (SchwartzMap.derivCLM ℂ ℂ F))

private theorem angular_continuous (F : 𝓢(ℝ, ℂ)) :
    Continuous (areaMonopoleLogitTransform F) :=
  ((𝓕 F : 𝓢(ℝ, ℂ)).continuous.comp (continuous_id.div_const _)).div_const _

private theorem angular_memLp (c : Constants) (F : 𝓢(ℝ, ℂ)) :
    MemLp (areaMonopoleLogitTransform F) 2 (areaMonopoleLogitGraphMeasure c) := by
  rw [graphMemLp_iff c (angular_continuous F)]
  refine ((angular_sq_bound_integrable F).const_mul (graphBound c)).mono'
    ((areaMonopoleLogitGraphWeight_continuous c).mul
      ((angular_continuous F).norm.pow 2)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (areaMonopoleLogitGraphWeight_pos c p).le (sq_nonneg _)),
    ← mul_assoc]
  gcongr
  exact graphWeight_le c p

private theorem angular_bound (c : Constants) (F : 𝓢(ℝ, ℂ)) :
    ‖(angular_memLp c F).toLp _‖^2 ≤ graphBound c *
      ((∫ x, ‖F x‖^2) + ∫ x, ‖SchwartzMap.derivCLM ℂ ℂ F x‖^2) := by
  rw [graphLp_sq]
  calc
    _ ≤ ∫ p, graphBound c * ((1 + p^2) * ‖areaMonopoleLogitTransform F p‖^2) := by
      apply integral_mono ((graphMemLp_iff c (angular_continuous F)).mp (angular_memLp c F))
        ((angular_sq_bound_integrable F).const_mul _)
      intro p
      dsimp only
      rw [← mul_assoc]
      gcongr
      exact graphWeight_le c p
    _ = _ := by
      simp_rw [add_mul, one_mul, angular_derivative_sq]
      rw [integral_const_mul, integral_add (angular_sq_integrable F)
        (angular_sq_integrable (SchwartzMap.derivCLM ℂ ℂ F)),
        angular_plancherel, angular_plancherel]

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def cutoff (n : ℕ) (x : ℝ) : ℝ := bump (((n : ℝ) + 1)⁻¹ * x)

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  bump.contDiff.comp (by fun_prop)

private theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) := by
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  have ha : a ≠ 0 := by positivity
  have hb : HasCompactSupport (bump : ℝ → ℝ) := bump.hasCompactSupport
  exact hb.comp_smul (c := a) ha

set_option maxHeartbeats 500000 in
private theorem cutoff_eventually (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, cutoff n x = 1 ∧ deriv (cutoff n) x = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hr : 0 < (n : ℝ) + 1 := by positivity
  have hm : ((n : ℝ) + 1)⁻¹ * x ∈ Metric.ball (0 : ℝ) bump.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.2 hr.le),
      inv_mul_eq_div, div_lt_iff₀ hr]
    change |x| < 1 * ((n : ℝ) + 1)
    have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc : ContinuousAt (fun y : ℝ => ((n : ℝ) + 1)⁻¹ * y) x :=
    (continuous_const.mul continuous_id).continuousAt
  have he : cutoff n =ᶠ[𝓝 x] (1 : ℝ → ℝ) :=
    (bump.eventuallyEq_one_of_mem_ball hm).comp_tendsto hc
  refine ⟨he.self_of_nhds, he.deriv_eq.trans ?_⟩
  exact deriv_const x 1

private theorem cutoff_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, ‖deriv (cutoff n) x‖ ≤ M := by
  have hb : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
  have hC : Continuous (fun x => ‖deriv (bump : ℝ → ℝ) x‖) :=
    (hb.continuous_deriv (by simp)).norm
  obtain ⟨z, hz⟩ := hC.exists_forall_ge_of_hasCompactSupport (bump.hasCompactSupport.deriv.norm)
  refine ⟨_, norm_nonneg (deriv (bump : ℝ → ℝ) z), fun n x => ?_⟩
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  have hD : deriv (cutoff n) x = deriv (bump : ℝ → ℝ) (a * x) * a :=
    (((hb.differentiable (by simp)) (a * x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul a)).deriv.trans (by simp)
  have ha : ‖a‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  rw [hD, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans (hz _)

private def cut (F : 𝓢(ℝ, ℂ)) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((cutoff_compact n).smul_right (f' := (F : ℝ → ℂ))).toSchwartzMap
    ((cutoff_smooth n).smul (F.smooth'))

private theorem cut_apply (F : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) :
    cut F n x = cutoff n x • F x := rfl

private theorem cut_error (F : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) :
    (cut F n - F) x = (cutoff n x - 1) • F x := by
  simp only [sub_apply, cut_apply, sub_smul, one_smul]

private theorem cut_deriv_error (F : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) :
    SchwartzMap.derivCLM ℂ ℂ (cut F n - F) x =
      deriv (cutoff n) x • F x + (cutoff n x - 1) • SchwartzMap.derivCLM ℂ ℂ F x := by
  simp only [SchwartzMap.derivCLM_apply]
  have hχ := ((cutoff_smooth n).differentiable (by simp) x).hasDerivAt
  have hF := (F.differentiable x).hasDerivAt
  have hd := (hχ.sub_const 1).smul hF
  rw [show ((cut F n - F : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
    (fun x => (cutoff n x - 1) • F x) from funext (cut_error F n)]
  exact hd.deriv.trans (add_comm _ _)

private theorem cutoff_sub_one_bound (n : ℕ) (x : ℝ) : ‖cutoff n x - 1‖ ≤ 1 := by
  have hp : 0 ≤ cutoff n x := bump.nonneg
  have hq : cutoff n x ≤ 1 := bump.le_one
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hq)]
  linarith

private theorem cut_tendsto (F : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n => ∫ x, ‖(cut F n - F) x‖^2) atTop (𝓝 0) := by
  have hF := (memLp_two_iff_integrable_sq_norm F.continuous.aestronglyMeasurable).mp (F.memLp 2)
  simpa only [integral_zero, Pi.pow_apply] using
    (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun x => ‖F x‖^2)
      (fun n => (((cut F n - F).continuous.norm).pow 2).aestronglyMeasurable)
      hF
      (fun n => ae_of_all _ fun x => by
        simp only [Pi.pow_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _), cut_error, norm_smul]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_sub_one_bound n x))
      (ae_of_all _ fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [cutoff_eventually x] with n hn
        simp only [Pi.pow_apply]
        rw [cut_error, hn.1, sub_self, zero_smul, norm_zero, zero_pow (by decide : 2 ≠ 0)]))

private theorem cut_deriv_tendsto (F : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n => ∫ x, ‖SchwartzMap.derivCLM ℂ ℂ (cut F n - F) x‖^2) atTop (𝓝 0) := by
  obtain ⟨M, hM, hD⟩ := cutoff_deriv_bound
  let G := SchwartzMap.derivCLM ℂ ℂ F
  have hF := (memLp_two_iff_integrable_sq_norm F.continuous.aestronglyMeasurable).mp (F.memLp 2)
  have hG := (memLp_two_iff_integrable_sq_norm G.continuous.aestronglyMeasurable).mp (G.memLp 2)
  have hB : Integrable (fun x => 2 * M^2 * ‖F x‖^2 + 2 * ‖G x‖^2) :=
    (hF.const_mul _).add (hG.const_mul _)
  simpa only [integral_zero, Pi.pow_apply] using
    (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun x => 2 * M^2 * ‖F x‖^2 + 2 * ‖G x‖^2)
      (fun n => (((SchwartzMap.derivCLM ℂ ℂ (cut F n - F)).continuous.norm).pow 2).aestronglyMeasurable)
      hB
      (fun n => ae_of_all _ fun x => by
        simp only [Pi.pow_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _), cut_deriv_error]
        calc
          _ ≤ (M * ‖F x‖ + ‖G x‖)^2 := by
            gcongr
            refine (norm_add_le _ _).trans ?_
            simp only [norm_smul]
            exact add_le_add (mul_le_mul_of_nonneg_right (hD n x) (norm_nonneg _))
              (mul_le_of_le_one_left (norm_nonneg _) (cutoff_sub_one_bound n x))
          _ ≤ _ := by nlinarith [sq_nonneg (M * ‖F x‖ - ‖G x‖)])
      (ae_of_all _ fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [cutoff_eventually x] with n hn
        simp only [Pi.pow_apply]
        rw [cut_deriv_error, hn.1, hn.2, sub_self, zero_smul, zero_smul, add_zero, norm_zero,
          zero_pow (by decide : 2 ≠ 0)]))

/-- Schwartz profiles viewed in the exact scalar graph space. -/
def areaMonopoleLogitGraphFourier (c : Constants) (F : 𝓢(ℝ, ℂ)) :
    Lp ℂ 2 (areaMonopoleLogitGraphMeasure c) :=
  (angular_memLp c F).toLp _

private theorem graphFourier_sub (c : Constants) (F G : 𝓢(ℝ, ℂ)) :
    areaMonopoleLogitGraphFourier c (F - G) =
      areaMonopoleLogitGraphFourier c F - areaMonopoleLogitGraphFourier c G := by
  rw [areaMonopoleLogitGraphFourier, areaMonopoleLogitGraphFourier,
    areaMonopoleLogitGraphFourier, ← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun p => by
    have h : (𝓕 (F - G) : 𝓢(ℝ, ℂ)) = 𝓕 F - 𝓕 G :=
      (fourierₗ ℂ (𝓢(ℝ, ℂ))).map_sub F G
    change (𝓕 (F - G) : 𝓢(ℝ, ℂ)) (p / scale) / (Real.sqrt scale : ℂ) =
      (𝓕 F : 𝓢(ℝ, ℂ)) (p / scale) / (Real.sqrt scale : ℂ) -
        (𝓕 G : 𝓢(ℝ, ℂ)) (p / scale) / (Real.sqrt scale : ℂ)
    rw [h]
    exact sub_div _ _ _

private theorem cut_fourier_tendsto (c : Constants) (F : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n => areaMonopoleLogitGraphFourier c (cut F n)) atTop
      (𝓝 (areaMonopoleLogitGraphFourier c F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := squeeze_zero (fun n => sq_nonneg ‖areaMonopoleLogitGraphFourier c (cut F n - F)‖)
    (fun n => angular_bound c (cut F n - F))
    (by simpa only [add_zero, mul_zero] using
      ((cut_tendsto F).add (cut_deriv_tendsto F)).const_mul (graphBound c))
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, graphFourier_sub] using h.sqrt

private theorem exists_angular_inverse {g : ℝ → ℂ}
    (hg : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g) :
    ∃ F : 𝓢(ℝ, ℂ), areaMonopoleLogitTransform F = g := by
  let G : 𝓢(ℝ, ℂ) :=
    ((hg.comp_smul scale_pos.ne').smul_left (f := fun _ => (Real.sqrt scale : ℂ))).toSchwartzMap
      (contDiff_const.smul (hgs.comp (by fun_prop)))
  use 𝓕⁻ G
  funext p
  rw [areaMonopoleLogitTransform, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  have hp : scale * (p / scale) = p := by field_simp [scale_pos.ne']
  change (Real.sqrt scale : ℂ) * g (scale * (p / scale)) / (Real.sqrt scale : ℂ) = g p
  rw [hp, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 scale_pos).ne')]

/-- The transforms of compact smooth complex logit profiles are dense in the exact
scalar Tomita graph norm, with Lebesgue measure in angular frequency. -/
theorem areaMonopoleLogitGraphCore_dense (c : Constants) :
    Dense {v : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c) |
      ∃ f : ℝ → ℂ, HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        v =ᵐ[areaMonopoleLogitGraphMeasure c] areaMonopoleLogitTransform f} := by
  let μ := areaMonopoleLogitGraphMeasure c
  let s : Set (Lp ℂ 2 μ) := {v |
      ∃ f : ℝ → ℂ, HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ v =ᵐ[μ] areaMonopoleLogitTransform f}
  have hd : Dense {v : Lp ℂ 2 μ | ∃ g : ℝ → ℂ, v =ᵐ[μ] g ∧
      HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top
  intro v
  change v ∈ closure s
  refine (closure_minimal (t := closure s) ?_ isClosed_closure) (hd v)
  intro z hz
  obtain ⟨g, hzg, hg, hgs⟩ := hz
  obtain ⟨F, hF⟩ := exists_angular_inverse hg hgs
  have hEq : z = areaMonopoleLogitGraphFourier c F := by
    apply Lp.ext
    rw [← hF] at hzg
    exact hzg.trans (MemLp.coeFn_toLp (angular_memLp c F)).symm
  rw [hEq]
  apply mem_closure_of_tendsto (cut_fourier_tendsto c F)
  exact Eventually.of_forall fun n => ⟨cut F n, (cutoff_compact n).smul_right,
    (cut F n).smooth', MemLp.coeFn_toLp (angular_memLp c (cut F n))⟩

private theorem angular_integral (f : ℝ → ℂ) (p : ℝ) :
    areaMonopoleLogitTransform f p =
      (∫ x, cis (-p*x) * f x) / (Real.sqrt scale : ℂ) := by
  rw [areaMonopoleLogitTransform, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : -2 * Real.pi * x * (p / scale) = -p*x := by
    unfold scale
    field_simp [Real.pi_ne_zero]
  rw [he]
  simp only [cis, smul_eq_mul, mul_comm Complex.I]

/-- Conjugating the logit test profile implements the frequency reflection and
conjugation of scalar Tomita. The sign uses the negative-exponent transform. -/
theorem areaMonopoleLogitTransform_conj (f : ℝ → ℂ) (p : ℝ) :
    areaMonopoleLogitTransform (fun x => conj (f x)) p =
      conj (areaMonopoleLogitTransform f (-p)) := by
  rw [angular_integral, angular_integral, map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul, cis, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, neg_neg]
  have he : Complex.I * ((-p*x : ℝ) : ℂ) = -Complex.I * ((p*x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he]

private theorem angular_complexify {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (p : ℝ) :
    areaMonopoleLogitTransform (fun x => (f x : ℂ) + Complex.I * (g x : ℂ)) p =
      transform1 f p + Complex.I * transform1 g p := by
  rw [angular_integral, transform1_of_integrable hf, transform1_of_integrable hg]
  have hi (v : ℝ → ℝ) (hv : Integrable v) :
      Integrable (fun x => cis (-p*x) * (v x : ℂ)) := by
    have hc : Continuous (fun x : ℝ => cis (-p*x)) := by unfold cis; fun_prop
    refine hv.norm.mono' (hc.aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hv).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp [cis, Complex.norm_exp, mul_comm Complex.I, Complex.mul_re]
  simp_rw [mul_add, mul_left_comm _ Complex.I]
  rw [integral_add (hi f hf) ((hi g hg).const_mul Complex.I), integral_const_mul,
    add_div, mul_div_assoc]

/-- The dense core uses the complex span of the original real compact smooth
profiles, expressed as the transforms of two such real profiles. -/
theorem areaMonopoleLogitGraphCore_realPair_dense (c : Constants) :
    Dense {v : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c) |
      ∃ f g : ℝ → ℝ, HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        v =ᵐ[areaMonopoleLogitGraphMeasure c] (fun p => transform1 f p + Complex.I * transform1 g p)} := by
  apply (areaMonopoleLogitGraphCore_dense c).mono
  intro v hv
  obtain ⟨h, hC, hS, hv⟩ := hv
  let f := Complex.reCLM ∘ h
  let g := Complex.imCLM ∘ h
  have hfC : HasCompactSupport f := hC.comp_left Complex.zero_re
  have hgC : HasCompactSupport g := hC.comp_left Complex.zero_im
  have hfS : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hS
  have hgS : ContDiff ℝ ∞ g := Complex.imCLM.contDiff.comp hS
  refine ⟨f, g, hfC, hfS, hgC, hgS, hv.trans (ae_of_all _ fun p => ?_)⟩
  have he : (fun x => (f x : ℂ) + Complex.I * (g x : ℂ)) = h := by
    funext x
    change (h x).re + Complex.I * ((h x).im : ℂ) = h x
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [← he]
  exact angular_complexify (hfS.continuous.integrable_of_hasCompactSupport hfC)
    (hgS.continuous.integrable_of_hasCompactSupport hgC) p

end QG.Scalar.Laboratory
