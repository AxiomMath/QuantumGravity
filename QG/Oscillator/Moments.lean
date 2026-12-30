import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Moment determinacy for sequences with an exponential bound in the square root. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace QG.Oscillator

private theorem interval_subset_integrableExpSet {a : ℝ} {μ : Measure ℝ}
    (h : Integrable (fun x : ℝ => Real.exp (a * |x|)) μ) :
    Ioo (-a) a ⊆ interior (integrableExpSet id μ) := by
  apply interior_maximal _ isOpen_Ioo
  intro t ht
  change Integrable (fun x : ℝ => Real.exp (t * x)) μ
  refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    t * x ≤ |t * x| := le_abs_self _
    _ = |t| * |x| := abs_mul _ _
    _ ≤ a * |x| := mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (abs_nonneg _)

private theorem measure_eq_of_moments {a : ℝ} (ha : 0 < a) {μ ν : Measure ℝ}
    (hμ : Integrable (fun x : ℝ => Real.exp (a * |x|)) μ)
    (hν : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hm : ∀ k : ℕ, (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν) :
    μ = ν := by
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have hμ₀ := interval_subset_integrableExpSet hμ hzero
  have hν₀ := interval_subset_integrableExpSet hν hzero
  have finite_of_zero {ρ : Measure ℝ} (h : 0 ∈ interior (integrableExpSet id ρ)) :
      IsFiniteMeasure ρ := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    simpa using integrable_of_mem_integrableExpSet (interior_subset h)
  have : IsFiniteMeasure μ := finite_of_zero hμ₀
  have : IsFiniteMeasure ν := finite_of_zero hν₀
  have analyticAtZero {ρ : Measure ℝ} (h : 0 ∈ interior (integrableExpSet id ρ)) :
      AnalyticAt ℂ (complexMGF id ρ) 0 :=
    analyticAt_complexMGF (by simpa using h)
  have derivAtZero {ρ : Measure ℝ} (h : 0 ∈ interior (integrableExpSet id ρ)) (k : ℕ) :
      iteratedDeriv k (complexMGF id ρ) 0 = ((∫ x, x ^ k ∂ρ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simpa using h)]
    simpa only [id_eq, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_pow]
      using (integral_complex_ofReal (f := fun x : ℝ => x ^ k) (μ := ρ))
  have hseries :
      (fun k => iteratedDeriv k (complexMGF id μ) 0 / (k.factorial : ℂ)) =
        fun k => iteratedDeriv k (complexMGF id ν) 0 / (k.factorial : ℂ) := by
    funext k
    rw [derivAtZero hμ₀, derivAtZero hν₀, hm k]
  have hlocal : complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν := by
    have h := (analyticAtZero hμ₀).hasFPowerSeriesAt.sub
      (analyticAtZero hν₀).hasFPowerSeriesAt
    rw [hseries, sub_self] at h
    exact h.eventually_eq_zero.mono fun z hz => sub_eq_zero.mp hz
  let strip : Set ℂ := Complex.reLm ⁻¹' Ioo (-a) a
  have hstrip : IsPreconnected strip :=
    ((convex_Ioo (-a) a).linear_preimage Complex.reLm).isPreconnected
  have hzeroStrip : (0 : ℂ) ∈ strip := by
    simpa [strip, Complex.reLm_coe] using hzero
  have analyticOnStrip {ρ : Measure ℝ} (h : Integrable (fun x : ℝ => Real.exp (a * |x|)) ρ) :
      AnalyticOnNhd ℂ (complexMGF id ρ) strip := by
    intro z hz
    exact analyticAt_complexMGF
      (interval_subset_integrableExpSet h (show z.re ∈ Ioo (-a) a from hz))
  have heq := (analyticOnStrip hμ).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnStrip hν) hstrip hzeroStrip hlocal
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact heq (by simpa [strip, Complex.reLm_coe, Complex.mul_re] using hzero)

private def atomic (v : ℕ → ℝ) (r : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal (v i) • Measure.dirac (r i)

private def symSqrt (v : ℕ → ℝ) : Measure ℝ :=
  atomic v (fun i => Real.sqrt (i : ℝ)) + atomic v (fun i => -Real.sqrt (i : ℝ))

private theorem integrable_exp_symSqrt {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) {a : ℝ}
    (hs : Summable (fun i => v i * Real.exp (a * Real.sqrt (i : ℝ)))) :
    Integrable (fun x : ℝ => Real.exp (a * |x|)) (symSqrt v) := by
  unfold symSqrt atomic
  apply integrable_add_measure.mpr
  constructor <;> apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  all_goals
    simpa only [ENNReal.toReal_ofReal (hv _), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] using hs

private theorem hasSum_integral_atomic {v r : ℕ → ℝ} {f : ℝ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hf : Integrable f (atomic v r)) :
    HasSum (fun i => v i * f (r i)) (∫ x, f x ∂atomic v r) := by
  unfold atomic at hf ⊢
  simpa only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hv _),
    smul_eq_mul] using hasSum_integral_measure hf

private theorem hasSum_moments_symSqrt {a : ℝ} (ha : 0 < a) {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hs : Summable (fun i => v i * Real.exp (a * Real.sqrt (i : ℝ)))) (k : ℕ) :
    HasSum (fun i => v i * (Real.sqrt (i : ℝ)) ^ k + v i * (-Real.sqrt (i : ℝ)) ^ k)
      (∫ x, x ^ k ∂symSqrt v) := by
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have hp : Integrable (fun x : ℝ => x ^ k) (symSqrt v) :=
    integrable_pow_of_mem_interior_integrableExpSet
      (interval_subset_integrableExpSet (integrable_exp_symSqrt hv hs) hzero) k
  unfold symSqrt at hp ⊢
  obtain ⟨hpos, hneg⟩ := integrable_add_measure.mp hp
  rw [integral_add_measure hpos hneg]
  exact (hasSum_integral_atomic hv hpos).add (hasSum_integral_atomic hv hneg)

private theorem atomic_sq_fiber (v r : ℕ → ℝ) (hr : ∀ i, (r i) ^ 2 = (i : ℝ)) (n : ℕ) :
    atomic v r {x : ℝ | x ^ 2 = (n : ℝ)} = ENNReal.ofReal (v n) := by
  have hmeas : MeasurableSet {x : ℝ | x ^ 2 = (n : ℝ)} :=
    (isClosed_eq (continuous_id.pow 2) continuous_const).measurableSet
  rw [atomic, Measure.sum_apply _ hmeas]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hmeas]
  rw [tsum_eq_single n]
  · simp [Set.indicator, hr]
  · intro i hi
    simp [Set.indicator, hr, hi]

private theorem symSqrt_sq_fiber (v : ℕ → ℝ) (n : ℕ) :
    symSqrt v {x : ℝ | x ^ 2 = (n : ℝ)} =
      ENNReal.ofReal (v n) + ENNReal.ofReal (v n) := by
  rw [symSqrt, Measure.add_apply, atomic_sq_fiber, atomic_sq_fiber]
  · intro i
    rw [neg_sq, Real.sq_sqrt (Nat.cast_nonneg i)]
  · exact fun i => Real.sq_sqrt (Nat.cast_nonneg i)

/-- If every power moment vanishes and the sequence is absolutely summable with an exponential
weight in the square root of the index, then every coefficient vanishes. -/
theorem sqrt_moments_unique {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ}
    (hs : Summable (fun n => |u n| * Real.exp (a * Real.sqrt (n : ℝ))))
    (hz : ∀ k : ℕ, HasSum (fun n => u n * (n : ℝ)^k) 0) :
    ∀ n, u n = 0 := by
  let pos : ℕ → ℝ := fun i => max (u i) 0
  let neg : ℕ → ℝ := fun i => max (-u i) 0
  have hpos : ∀ i, 0 ≤ pos i := fun _ => le_max_right _ _
  have hneg : ∀ i, 0 ≤ neg i := fun _ => le_max_right _ _
  have hsub (i : ℕ) : pos i - neg i = u i := max_zero_sub_max_neg_zero_eq_self _
  have summable_weight {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, v i ≤ |u i|) :
      Summable (fun i => v i * Real.exp (a * Real.sqrt (i : ℝ))) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hv i) (Real.exp_nonneg _))
      (fun i => mul_le_mul_of_nonneg_right (hle i) (Real.exp_nonneg _)) hs
  have hspos := summable_weight hpos fun i => max_le (le_abs_self _) (abs_nonneg (u i))
  have hsneg := summable_weight hneg fun i => max_le (neg_le_abs _) (abs_nonneg (u i))
  have hm (k : ℕ) : (∫ x, x ^ k ∂symSqrt pos) = ∫ x, x ^ k ∂symSqrt neg := by
    have hd := (hasSum_moments_symSqrt ha hpos hspos k).sub
      (hasSum_moments_symSqrt ha hneg hsneg k)
    apply sub_eq_zero.mp
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨m, rfl⟩ := he
      have hsquare (i : ℕ) : (Real.sqrt (i : ℝ)) ^ (m + m) = (i : ℝ) ^ m := by
        rw [← two_mul, pow_mul, Real.sq_sqrt (Nat.cast_nonneg i)]
      have hnegpow (i : ℕ) :
          (-Real.sqrt (i : ℝ)) ^ (m + m) = (Real.sqrt (i : ℝ)) ^ (m + m) :=
        Even.neg_pow ⟨m, rfl⟩ _
      have hpoint (i : ℕ) :
          (pos i * (Real.sqrt (i : ℝ)) ^ (m + m) + pos i * (-Real.sqrt (i : ℝ)) ^ (m + m)) -
            (neg i * (Real.sqrt (i : ℝ)) ^ (m + m) + neg i * (-Real.sqrt (i : ℝ)) ^ (m + m)) =
            2 * (u i * (i : ℝ) ^ m) := by
        rw [hnegpow, hsquare, ← hsub i]
        ring
      simp only [hpoint] at hd
      exact hd.unique (by simpa only [mul_zero] using (hz m).mul_left (2 : ℝ))
    · simp only [ho.neg_pow, mul_neg, add_neg_cancel, sub_self] at hd
      exact hd.unique hasSum_zero
  have heq := measure_eq_of_moments ha (integrable_exp_symSqrt hpos hspos)
    (integrable_exp_symSqrt hneg hsneg) hm
  intro n
  have hn := congrArg (fun μ : Measure ℝ => μ {x : ℝ | x ^ 2 = (n : ℝ)}) heq
  simp only [symSqrt_sq_fiber] at hn
  have hreal := congrArg ENNReal.toReal hn
  simp only [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hpos n), ENNReal.toReal_ofReal (hneg n)] at hreal
  rw [← hsub n]
  linarith

end QG.Oscillator
