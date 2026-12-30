import QG.Scalar.Measurements.Area.LowBlock.RadialFit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Measure bounds for compact positive radial densities. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Area.LowBlock

def radialDensityMeasure (f : ℝ → ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (x^(n+1)*f x))

private theorem radialDensity_measurable {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (x^(n+1)*f x)) :=
  ((continuous_id.pow (n+1)).mul hf).measurable.ennreal_ofReal

theorem integral_radialDensityMeasure {f : ℝ → ℝ} (hf : Continuous f) (hnonneg : ∀ x, 0 ≤ f x)
    (n : ℕ) (g : ℝ → ℝ) :
    (∫ x, g x ∂radialDensityMeasure f n) =
      ∫ x in Ioi (0 : ℝ), x^(n+1)*f x*g x := by
  rw [radialDensityMeasure, integral_withDensity_eq_integral_toReal_smul (radialDensity_measurable hf n)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (mem_Ioi.mp hx).le _) (hnonneg x)),smul_eq_mul]

private theorem radialDensityMeasure_support {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ x ∈ Ioi (0 : ℝ), x ∉ Icc (1/4 : ℝ) 2 → f x = 0) (n : ℕ) :
    ∀ᵐ x ∂radialDensityMeasure f n, x ∈ Icc (1/4 : ℝ) 2 := by
  rw [radialDensityMeasure, ae_withDensity_iff (radialDensity_measurable hf n)]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx hweight
  by_contra h
  simp [hs x hx h] at hweight

private theorem radialDensityMeasure_eq_restrict {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ x ∈ Ioi (0 : ℝ), x ∉ Icc (1/4 : ℝ) 2 → f x = 0) (n : ℕ) :
    radialDensityMeasure f n =
      (volume.restrict (Icc (1/4 : ℝ) 2)).withDensity (fun x => ENNReal.ofReal (x^(n+1)*f x)) := by
  calc
    _ = (radialDensityMeasure f n).restrict (Icc (1/4 : ℝ) 2) :=
      (Measure.restrict_eq_self_of_ae_mem (radialDensityMeasure_support hf hs n)).symm
    _ = _ := by
      rw [radialDensityMeasure, restrict_withDensity measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr]
      intro x hx
      exact (by norm_num : (0 : ℝ) < 1/4).trans_le hx.1

private theorem exponential_budget (a : ℝ) :
    ∃ K : ℕ, ∀ m ≥ K, a*(2 : ℝ)^(m+1) ≤ Real.exp ((m : ℝ)^2) := by
  obtain ⟨K,hK⟩ := exists_nat_ge a
  refine ⟨K+2,fun m hm => ?_⟩
  have hKexp : a ≤ Real.exp K := hK.trans (by linarith [Real.add_one_le_exp (K : ℝ)])
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm' : (K : ℝ)+2 ≤ m := by exact_mod_cast hm
  have hM : (2 : ℝ) ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) K]
  calc
    _ ≤ Real.exp K * (2 : ℝ)^(m+1) := mul_le_mul_of_nonneg_right hKexp (by positivity)
    _ ≤ Real.exp K * (Real.exp 1)^(m+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]

private theorem exponential_floor {b : ℝ} (hb : 0 < b) :
    ∃ K : ℕ, ∀ m ≥ K, Real.exp (-((m : ℝ)^2)) ≤ b*(1/2 : ℝ)^(m+1) := by
  obtain ⟨K,hK⟩ := exponential_budget b⁻¹
  refine ⟨K,fun m hm => ?_⟩
  rw [Real.exp_neg]
  have hh := inv_anti₀ (by positivity : 0 < b⁻¹ * (2 : ℝ)^(m+1)) (hK m hm)
  simpa only [mul_inv, inv_inv, ← inv_pow, one_div] using hh

/-- Compact support, exponential mass and a Lebesgue lower bound for
the density `x^(n+1) * f x`, uniformly over `n ≤ m`. -/
theorem radialDensityMeasure_bounds {f : ℝ → ℝ} (hf : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) (hs : ∀ x ∈ Ioi (0 : ℝ), x ∉ Icc (1/4 : ℝ) 2 → f x = 0)
    (hpos : ∀ x ∈ Icc (1/2 : ℝ) (3/2), 0 < f x) :
    ∃ K : ℕ, ∀ m ≥ K, ∀ n ≤ m,
      (∀ᵐ x ∂radialDensityMeasure f n, x ∈ Icc (1/4 : ℝ) 2) ∧
      radialDensityMeasure f n univ ≤ ENNReal.ofReal (Real.exp ((m : ℝ)^2)) ∧
      ENNReal.ofReal (Real.exp (-((m : ℝ)^2))) • volume.restrict (Icc (1/2 : ℝ) (3/2)) ≤
        radialDensityMeasure f n := by
  obtain ⟨x,hx,hmax⟩ := (isCompact_Icc (α := ℝ)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1/4 : ℝ) ≤ 2)) hf.continuousOn
  obtain ⟨y,hy,hmin⟩ := (isCompact_Icc (α := ℝ)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1/2 : ℝ) ≤ 3/2)) hf.continuousOn
  obtain ⟨K₁,hK₁⟩ := exponential_budget (2*f x)
  obtain ⟨K₂,hK₂⟩ := exponential_floor (hpos y hy)
  refine ⟨max K₁ K₂,fun m hm n hn => ⟨radialDensityMeasure_support hf hs n, ?_, ?_⟩⟩
  · rw [radialDensityMeasure_eq_restrict hf hs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hI : (volume : Measure ℝ).restrict (Icc (1/4 : ℝ) 2) univ ≤ ENNReal.ofReal 2 := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
      norm_num
    have hF : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (1/4 : ℝ) 2)),
        ENNReal.ofReal (t^(n+1)*f t) ≤ ENNReal.ofReal ((2 : ℝ)^(m+1)*f x) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
      have ht₀ := (by norm_num : (0 : ℝ) ≤ 1/4).trans ht.1
      exact ENNReal.ofReal_le_ofReal (mul_le_mul
        ((pow_le_pow_left₀ ht₀ ht.2 _).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        (hmax ht) (hnonneg _) (by positivity))
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal ((2 : ℝ)^(m+1)*f x)
          ∂((volume : Measure ℝ).restrict (Icc (1/4 : ℝ) 2)) := lintegral_mono_ae hF
      _ ≤ ENNReal.ofReal ((2 * f x)*(2 : ℝ)^(m+1)) := by
        rw [lintegral_const, show (2 * f x)*(2 : ℝ)^(m+1) = ((2 : ℝ)^(m+1)*f x)*2 by ring,
          ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ)^(m+1)*f x from
            mul_nonneg (by positivity) (hnonneg x))]
        exact mul_le_mul_right hI _
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hK₁ m ((le_max_left _ _).trans hm))
  · rw [radialDensityMeasure_eq_restrict hf hs]
    rw [← withDensity_const]
    refine Measure.le_iff.mpr (fun s hs' => ?_)
    rw [withDensity_apply _ hs', withDensity_apply _ hs']
    have hL : ∀ᵐ t ∂(((volume : Measure ℝ).restrict (Icc (1/2 : ℝ) (3/2))).restrict s),
        ENNReal.ofReal (Real.exp (-((m : ℝ)^2))) ≤ ENNReal.ofReal (t^(n+1)*f t) := by
      filter_upwards [ae_restrict_of_ae (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc)] with t ht
      have hbase : (0 : ℝ) ≤ 1/2 := by norm_num
      have ht' : (1/2 : ℝ)^(m+1) ≤ t^(n+1) :=
        (pow_le_pow_of_le_one hbase (by norm_num) (by omega)).trans
          (pow_le_pow_left₀ hbase ht.1 _)
      refine ENNReal.ofReal_le_ofReal ((hK₂ m ((le_max_right _ _).trans hm)).trans ?_)
      rw [mul_comm (f y)]
      exact mul_le_mul ht' (hmin ht) (hpos y hy).le (pow_nonneg (hbase.trans ht.1) _)
    refine (lintegral_mono_ae hL).trans (lintegral_mono' ?_ (le_refl _))
    exact Measure.restrict_mono le_rfl (Measure.restrict_mono
      (Icc_subset_Icc (by norm_num) (by norm_num)) le_rfl)

end QG.Scalar.Measurements.Area.LowBlock
