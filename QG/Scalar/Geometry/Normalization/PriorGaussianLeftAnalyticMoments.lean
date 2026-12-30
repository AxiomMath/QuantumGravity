import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Nonnegative laws have every polynomial moment when their Laplace
transform has a real analytic extension through zero. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.PriorGaussian

/-- The analytic extension on the left controls each moment of the
original law, with no assumption about its exponential moments on the right. -/
theorem moments_finite_of_left_analytic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hX₀ : ∀ z, 0 ≤ X z) {G : ℝ → ℝ} (hG : AnalyticAt ℝ G 0)
    {δ : ℝ} (hδ : 0 < δ) (hEq : Set.EqOn (mgf X μ) G (Set.Ioo (-δ) 0)) (k : ℕ) :
    (∫⁻ z, ENNReal.ofReal (X z ^ k) ∂μ) < ⊤ := by
  have hExp (u : ℝ) (hu : u < 0) : u ∈ interior (integrableExpSet X μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_Iio.eventually_mem (show u ∈ Set.Iio 0 from hu)] with v hv
    change Integrable (fun z => Real.exp (v * X z)) μ
    apply (integrable_const (1 : ℝ)).mono' ((measurable_const.mul hX).exp.aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hv.le (hX₀ z))
  let u (j : ℕ) : ℝ := (-δ / 2) * (1 / ((j : ℝ) + 1))
  have hU (j : ℕ) : u j ∈ Set.Ioo (-δ) 0 := by
    have hA : 0 < (1 : ℝ) / ((j : ℝ) + 1) := by positivity
    have hB : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨?_, mul_neg_of_neg_of_pos (by linarith) hA⟩
    have h := mul_le_mul_of_nonpos_left hB (show -δ / 2 ≤ 0 by linarith)
    dsimp only [u]
    linarith
  have hU₀ : Tendsto u atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-δ / 2)
  let f (j : ℕ) (z : Ω) : ℝ := X z ^ k * Real.exp (u j * X z)
  have hf (j : ℕ) (z : Ω) : 0 ≤ f j z := mul_nonneg (pow_nonneg (hX₀ z) _) (Real.exp_nonneg _)
  have hfM (j : ℕ) : Measurable (fun z => ENNReal.ofReal (f j z)) :=
    ((hX.pow_const k).mul (measurable_const.mul hX).exp).ennreal_ofReal
  have hfI (j : ℕ) : Integrable (f j) μ :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hExp (u j) (hU j).2) k
  have hPoint (z : Ω) :
      Tendsto (fun j => ENNReal.ofReal (f j z)) atTop (𝓝 (ENNReal.ofReal (X z ^ k))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    change Tendsto (fun j => X z ^ k * Real.exp (u j * X z)) atTop (𝓝 (X z ^ k))
    simpa only [Function.comp_apply, zero_mul, Real.exp_zero, mul_one] using
      ((Real.continuous_exp.continuousAt.tendsto.comp (hU₀.mul_const (X z))).const_mul (X z ^ k))
  have hD (j : ℕ) : iteratedDeriv k G (u j) = ∫ z, f j z ∂μ := by
    have hLoc : mgf X μ =ᶠ[𝓝 (u j)] G :=
      (isOpen_Ioo.eventually_mem (hU j)).mono fun v hv => hEq hv
    rw [← hLoc.iteratedDeriv_eq k, iteratedDeriv_mgf (hExp (u j) (hU j).2)]
  have hLim : Tendsto (fun j => ∫⁻ z, ENNReal.ofReal (f j z) ∂μ) atTop
      (𝓝 (ENNReal.ofReal (iteratedDeriv k G 0))) := by
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hfI _) (ae_of_all _ (hf _)), ← hD]
    rw [iteratedDeriv_eq_iterate]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hG.iterated_deriv k).continuousAt.tendsto.comp hU₀)
  calc
    _ = ∫⁻ z, Filter.liminf (fun j => ENNReal.ofReal (f j z)) atTop ∂μ :=
      lintegral_congr fun z => (hPoint z).liminf_eq.symm
    _ ≤ Filter.liminf (fun j => ∫⁻ z, ENNReal.ofReal (f j z) ∂μ) atTop :=
      lintegral_liminf_le hfM
    _ = ENNReal.ofReal (iteratedDeriv k G 0) := hLim.liminf_eq
    _ < ⊤ := ENNReal.ofReal_lt_top

end QG.Scalar.Geometry.PriorGaussian
