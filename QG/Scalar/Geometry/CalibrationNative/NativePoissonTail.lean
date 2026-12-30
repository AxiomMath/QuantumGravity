import Mathlib.Probability.Distributions.Poisson.Basic

/-! Exponential tails for the total coherent occupation. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace QG.Scalar.Geometry.NativePoissonTail

private theorem poissonExpTerm (rate : ℝ≥0) (t : ℝ) (n : ℕ) :
    Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / n.factorial * Real.exp (t * n) =
      Real.exp (-(rate : ℝ)) * (((rate : ℝ) * Real.exp t) ^ n / n.factorial) := by
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) t]
  ring

private theorem poissonExp_integral (rate : ℝ≥0) (t : ℝ) :
    ∫ n : ℕ, Real.exp (t * n) ∂poissonMeasure rate =
      Real.exp ((rate : ℝ) * (Real.exp t - 1)) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul, poissonExpTerm, tsum_mul_left,
    (NormedSpace.expSeries_div_hasSum_exp ((rate : ℝ) * Real.exp t)).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 1
  ring

private theorem poissonExp_integrable (rate : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => Real.exp (t * n)) (poissonMeasure rate) := by
  rw [integrable_poissonMeasure_iff]
  simp only [Real.norm_of_nonneg (Real.exp_nonneg _), poissonExpTerm]
  exact (NormedSpace.expSeries_div_hasSum_exp ((rate : ℝ) * Real.exp t)).summable.mul_left _

private theorem poisson_mean_succ (rate : ℝ≥0) (n : ℕ) :
    Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ (n + 1) / (n + 1).factorial * (n + 1 : ℝ) =
      (rate : ℝ) * (Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / n.factorial) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

/-- The first moment of the real occupation is exactly the Poisson rate. -/
theorem poisson_count_mean (rate : ℝ≥0) :
    ∫ x : ℝ, x ∂(poissonMeasure rate).map (Nat.cast : ℕ → ℝ) = (rate : ℝ) := by
  rw [integral_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
    (show Continuous (fun x : ℝ => x) from continuous_id).aestronglyMeasurable, integral_poissonMeasure]
  simp only [smul_eq_mul]
  let a (n : ℕ) := Real.exp (-(rate : ℝ)) * (rate : ℝ)^n / n.factorial * (n : ℝ)
  change ∑' n, a n = _
  have htail : HasSum (fun n => a (n + 1)) (rate : ℝ) := by
    convert (hasSum_one_poissonMeasure rate).mul_left (rate : ℝ) using 1
    · funext n
      simp only [a, Nat.cast_add, Nat.cast_one, poisson_mean_succ]
    · simp
  have ha : Summable a := (summable_nat_add_iff 1).mp htail.summable
  rw [ha.tsum_eq_zero_add, htail.tsum_eq]
  simp [a]

/-- The exact exponential moment of the occupation law gives a bound for
all real thresholds, including between consecutive integers. -/
theorem poisson_upper_tail (rate : ℝ≥0) {t a : ℝ} (ht : 0 ≤ t) :
    ((poissonMeasure rate).map (Nat.cast : ℕ → ℝ)).real (Ioi a) ≤
      Real.exp ((rate : ℝ) * (Real.exp t - 1) - t * a) := by
  let A : Set ℕ := (Nat.cast : ℕ → ℝ) ⁻¹' Ioi a
  have hA : MeasurableSet A := (measurable_of_countable (Nat.cast : ℕ → ℝ)) measurableSet_Ioi
  have hIndicator : (∫ n, A.indicator (fun _ => (1 : ℝ)) n ∂poissonMeasure rate) =
      ((poissonMeasure rate).map (Nat.cast : ℕ → ℝ)).real (Ioi a) := by
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one, measureReal_def,
      measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
  rw [← hIndicator]
  have hInt := (poissonExp_integrable rate t).const_mul (Real.exp (-t * a))
  have hEst : ∀ n : ℕ, A.indicator (fun _ => (1 : ℝ)) n ≤
      Real.exp (-t * a) * Real.exp (t * n) := by
    intro n
    by_cases hn : (n : ℝ) ∈ Ioi a
    · rw [indicator_of_mem (show n ∈ A from hn), ← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hn.le)])
    · rw [indicator_of_notMem (show n ∉ A from hn)]
      positivity
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _))
    hInt (Eventually.of_forall hEst)).trans_eq ?_
  rw [integral_const_mul, poissonExp_integral, ← Real.exp_add]
  congr 1
  ring

/-- Uniform at a fixed squared-scale margin `η` under the plateau edge
`e`. The rate retains the dependence on both two physical count prices. -/
theorem poisson_scaled_upper_tail (rate : ℝ≥0) {r e η : ℝ} (hr : 0 < r) (he : 0 < e) (hη : 0 < η)
    (hMean : (rate : ℝ) ≤ r ^ 2 * (e - η)) :
    ((poissonMeasure rate).map (Nat.cast : ℕ → ℝ)).real (Ioi (r ^ 2 * e)) ≤
      Real.exp (-(r ^ 2 * η ^ 2 / (4 * e))) := by
  have hηe : η ≤ e := by
    have h := (NNReal.coe_nonneg rate).trans hMean
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sq_pos_of_pos hr))
  let t := η / (2 * e)
  have ht : 0 ≤ t := by positivity
  have ht₁ : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hExp : Real.exp t - 1 ≤ t + t^2 := by
    have h := le_abs_self (Real.exp t - 1 - t)
    have h' := Real.abs_exp_sub_one_sub_id_le (show |t| ≤ 1 by rwa [abs_of_nonneg ht])
    linarith
  refine (poisson_upper_tail rate ht).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ (rate : ℝ) * (t + t^2) - t * (r^2 * e) := by gcongr
    _ ≤ r^2 * (e-η) * (t+t^2) - t * (r^2 * e) := by gcongr
    _ ≤ r^2 * e * t^2 - r^2 * η * t := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg r) hη.le) (sq_nonneg t)]
    _ = _ := by dsimp [t]; field_simp; ring

end QG.Scalar.Geometry.NativePoissonTail
