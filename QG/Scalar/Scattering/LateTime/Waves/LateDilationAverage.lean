import QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation
import QG.Scalar.Scattering.Radial.RadialNonstationary

/-! A one-derivative quantitative dilation average for homogeneous phases. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

open private dilation_average_change from QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation
open private hasDerivAt_cis_radial from QG.Scalar.Scattering.Radial.RadialNonstationary

private theorem late_cis_continuous : Continuous cis := by
  unfold cis
  fun_prop

private theorem late_cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

private theorem late_dilation_interval_real {h : ℝ} (hh : 0 < h) :
    ((volume : Measure ℝ).restrict (Ioc 1 (1+h))).real univ = h := by
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    show (1 : ℝ) + h - 1 = h by ring, ENNReal.toReal_ofReal hh.le]

private theorem late_cis_interval_size {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    ‖∫ r in Ioc 1 (1+h), cis (r * ω)‖ ≤ h := by
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure ℝ).restrict (Ioc 1 (1+h)))
    (.of_forall fun r => (late_cis_norm (r * ω)).le)
  simpa only [late_dilation_interval_real hh, one_mul, mul_one] using h

private theorem late_cis_interval_tail {h ω : ℝ} (hh : 0 < h) (hω : ω ≠ 0) :
    ‖∫ r in Ioc 1 (1+h), cis (r * ω)‖ ≤ 2 / |ω| := by
  let d : ℂ := Complex.I * (ω : ℂ)
  have hD (r : ℝ) : HasDerivAt (fun t => cis (t * ω)) (cis (r * ω) * d) r := by
    simpa only [d, id_eq, one_mul] using
      hasDerivAt_cis_radial ((hasDerivAt_id r).mul_const ω)
  have hc : Continuous (fun r : ℝ => cis (r * ω) * d) :=
    (late_cis_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 1) (b := 1+h) (fun r _ => hD r) (hc.intervalIntegrable _ _)
  have hab : (1 : ℝ) ≤ 1+h := le_add_of_nonneg_right hh.le
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hab] at hFTC
  have hd : ‖d‖ = |ω| := by
    simp only [d, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (le_div_iff₀ (abs_pos.mpr hω)).mpr
  calc
    _ = ‖cis ((1+h) * ω) - cis (1 * ω)‖ := by rw [← hd, ← norm_mul, hFTC]
    _ ≤ ‖cis ((1+h) * ω)‖ + ‖cis (1 * ω)‖ := norm_sub_le _ _
    _ = 2 := by simp only [late_cis_norm, one_add_one_eq_two]

theorem late_dilation_average {n : ℕ} {e : Shell n → ℝ} (he : Measurable e)
    (hd : ∀ r : ℝ, 0 < r → ∀ k, e (r • k) = r * e k) {f : Shell n → ℂ}
    (hf : Integrable f) {h A M : ℝ} (hh : 0 < h) (hA : 0 < A)
    (hm : ∀ r ∈ Set.Icc 1 (1+h),
      (∫ k, ‖(r ^ Module.finrank ℝ (Shell n) : ℝ) • f (r • k) - f k‖) ≤ M) :
    ‖∫ k, cis (e k) * f k‖ ≤ M + (∫ k in {k | |e k| ≤ A}, ‖f k‖) +
      2 / (h * A) * ∫ k, ‖f k‖ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 1 (1+h))
  let J (ω : ℝ) := ∫ r, cis (r * ω) ∂ν
  let I := ∫ k, cis (e k) * f k
  let G (z : ℝ × Shell n) := cis (z.1 * e z.2) * f z.2
  let Q (r : ℝ) := ∫ k, G (r,k)
  have hν : ν.real univ = h := late_dilation_interval_real hh
  have hGmeas : AEStronglyMeasurable G (ν.prod volume) :=
    (late_cis_continuous.measurable.comp
      (measurable_fst.mul (he.comp measurable_snd))).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hG : Integrable G (ν.prod volume) := by
    refine (integrable_prod_iff hGmeas).2 ⟨.of_forall ?_, ?_⟩
    · intro r
      refine hf.bdd_mul (c := 1) ?_ (.of_forall fun k =>
        (late_cis_norm (r * e k)).le)
      exact (late_cis_continuous.measurable.comp (measurable_const.mul he)).aestronglyMeasurable
    · have hconst : Integrable (fun _ : ℝ => ∫ k, ‖f k‖) ν :=
        integrableOn_const measure_Ioc_lt_top.ne
      simpa only [G, norm_mul, late_cis_norm, one_mul] using hconst
  have hCompare (r : ℝ) (hr : r ∈ Ioc 1 (1+h)) : ‖I - Q r‖ ≤ M := by
    have hr₀ : 0 < r := zero_lt_one.trans hr.1
    let F (k : Shell n) : ℂ := (r ^ Module.finrank ℝ (Shell n) : ℝ) • f (r • k)
    have hF : Integrable F := by
      have hi : Integrable (fun k : Shell n => f (r • k)) :=
        (integrable_comp_smul_iff volume f hr₀.ne').2 hf
      exact hi.smul (r ^ Module.finrank ℝ (Shell n) : ℝ)
    have hphase (g : Shell n → ℂ) (hg : Integrable g) :
        Integrable (fun k => cis (r * e k) * g k) :=
      hg.bdd_mul (c := 1)
        ((late_cis_continuous.measurable.comp (measurable_const.mul he)).aestronglyMeasurable)
        (.of_forall fun k => (late_cis_norm (r * e k)).le)
    have hChange : I = ∫ k, cis (r * e k) * F k := by
      refine (dilation_average_change (fun k => cis (e k) * f k) hr₀).symm.trans ?_
      exact integral_congr_ae (.of_forall fun k => by simp only [F, hd r hr₀, mul_smul_comm])
    change ‖I - ∫ k, cis (r * e k) * f k‖ ≤ M
    rw [hChange, ← integral_sub (hphase F hF) (hphase f hf)]
    calc
      _ ≤ ∫ k, ‖cis (r * e k) * F k - cis (r * e k) * f k‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ k, ‖F k - f k‖ := by
        simp only [← mul_sub, norm_mul, late_cis_norm, one_mul]
      _ ≤ _ := hm r ⟨hr.1.le, hr.2⟩
  have hAvgChange : (∫ r, Q r ∂ν) = ∫ k, J (e k) * f k := by
    change (∫ r, (∫ k, G (r,k)) ∂ν) = _
    rw [← integral_prod _ hG, integral_prod_symm _ hG]
    simp only [G, J, integral_mul_const]
  have hCompareAvg : ‖h • I - ∫ r, Q r ∂ν‖ ≤ h * M := by
    have hconst : Integrable (fun _ : ℝ => I) ν := integrableOn_const measure_Ioc_lt_top.ne
    rw [← show (∫ _ : ℝ, I ∂ν) = h • I by rw [integral_const, hν],
      ← integral_sub hconst hG.integral_prod_left]
    have hbound := norm_integral_le_of_norm_le_const (μ := ν) (f := fun r => I - Q r)
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono hCompare)
    rw [hν, mul_comm M h] at hbound
    exact hbound
  let S : Set (Shell n) := {k | |e k| ≤ A}
  have hS : MeasurableSet S := measurableSet_le he.abs measurable_const
  have hLow : Integrable (S.indicator fun k => ‖f k‖) := hf.norm.indicator hS
  have hHigh k (hk : k ∉ S) : ‖J (e k)‖ ≤ 2 / A := by
    have hlt : A < |e k| := lt_of_not_ge hk
    have hne : e k ≠ 0 := abs_pos.mp (hA.trans hlt)
    exact (late_cis_interval_tail hh hne).trans
      (div_le_div_of_nonneg_left (by norm_num) hA hlt.le)
  have hAvgBound : ‖∫ r, Q r ∂ν‖ ≤
      h * (∫ k in S, ‖f k‖) + (2 / A) * (∫ k, ‖f k‖) := by
    rw [hAvgChange]
    refine (norm_integral_le_of_norm_le
      ((hLow.const_mul h).add (hf.norm.const_mul (2 / A))) (.of_forall ?_)).trans_eq ?_
    · intro k
      simp only [norm_mul, Pi.add_apply]
      by_cases hk : k ∈ S
      · rw [indicator_of_mem hk]
        exact (mul_le_mul_of_nonneg_right (late_cis_interval_size hh (e k)) (norm_nonneg _)).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [indicator_of_notMem hk, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (hHigh k hk) (norm_nonneg _)
    · simp only [Pi.add_apply]
      rw [integral_add (hLow.const_mul h) (hf.norm.const_mul (2 / A)), integral_const_mul,
        integral_const_mul, integral_indicator hS]
  apply le_of_mul_le_mul_left _ hh
  calc
    h * ‖I‖ = ‖(h • I - ∫ r, Q r ∂ν) + ∫ r, Q r ∂ν‖ := by
      rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hh.le]
    _ ≤ ‖h • I - ∫ r, Q r ∂ν‖ + ‖∫ r, Q r ∂ν‖ := norm_add_le _ _
    _ ≤ h * M + (h * (∫ k in S, ‖f k‖) + (2 / A) * (∫ k, ‖f k‖)) :=
      add_le_add hCompareAvg hAvgBound
    _ = _ := by field_simp [hh.ne', hA.ne']; ring

end QG.Scalar.Scattering
