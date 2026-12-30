import QG.Scalar.Scattering.Collision.Mixed.MixedRestChart

/-! Normalization and concentration of the common four-total envelope. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

local instance : (volume : Measure Four).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

theorem restBall_subset_futureCone {m δ : ℝ} (hδ : δ ≤ m / 2) :
    Metric.ball (m, (0 : Space3)) δ ⊆ futureCone := by
  intro P hP
  have h := Metric.mem_ball.mp hP
  rw [dist_eq_norm] at h
  have ht := (norm_fst_le (P - (m, (0 : Space3)))).trans_lt h
  have hs := (norm_snd_le (P - (m, (0 : Space3)))).trans_lt h
  simp only [Prod.fst_sub, Real.norm_eq_abs, Prod.snd_sub, sub_zero] at ht hs
  change ‖P.2‖ < P.1
  linarith [(abs_lt.mp ht).1]

theorem restWeight_sq {m δ : ℝ} (hδ : 0 < δ) (P : Four) :
    (((2 * Real.pi) ^ 4)⁻¹) * restWeight m δ P ^ 2 =
      (Metric.ball (m, (0 : Space3)) δ).indicator
        (fun _ => ((volume : Measure Four).real (Metric.ball 0 δ))⁻¹) P := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hvol : 0 < (volume : Measure Four).real (Metric.ball 0 δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne
  by_cases hP : P ∈ Metric.ball (m, (0 : Space3)) δ
  · have h := Metric.mem_ball.mp hP
    rw [dist_eq_norm] at h
    rw [restWeight, ite_eq_left h, indicator_of_mem hP, div_pow, Real.sq_sqrt hvol.le,
      ← pow_mul]
    field_simp
    ring
  · have h : ¬ ‖P - (m, (0 : Space3))‖ < δ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hP
    simp [restWeight, h, indicator_of_notMem hP]

theorem restBall_volume (m δ : ℝ) :
    (volume : Measure Four).real (Metric.ball (m, (0 : Space3)) δ) =
      volume.real (Metric.ball (0 : Four) δ) := by
  exact Measure.addHaar_real_ball_center volume _ _

/-- The canonically normalized total envelope evaluates any locally
integrable fibre pairing continuous at the rest total. -/
theorem tendsto_restWeight_average {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℝ} (hm : 0 < m) {f : Four → E}
    (hf : ContinuousAt f (m, 0)) {R : ℝ} (hR : 0 < R)
    (hi : IntegrableOn f (Metric.ball (m, 0) R) volume) :
    Tendsto (fun δ => ∫ P in futureCone,
      ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • f P)
      (𝓝[>] (0 : ℝ)) (𝓝 (f (m, 0))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : Four := (m, 0)
  obtain ⟨s, hs, hnear⟩ := Metric.continuousAt_iff.mp hf (ε / 2) (by positivity)
  have hmin : 0 < min (min (m / 2) R) s := lt_min (lt_min (by positivity) hR) hs
  filter_upwards [Ioo_mem_nhdsGT hmin] with δ hδ
  have hδm := (lt_min_iff.mp ((lt_min_iff.mp hδ.2).1)).1
  have hδR := (lt_min_iff.mp ((lt_min_iff.mp hδ.2).1)).2
  have hδs := (lt_min_iff.mp hδ.2).2
  let B := Metric.ball C δ
  let μ := (volume : Measure Four)
  have hB : B ⊆ futureCone := restBall_subset_futureCone hδm.le
  have hfin : μ B < ∞ := measure_ball_lt_top
  have hpos : 0 < μ.real B := ENNReal.toReal_pos (Metric.measure_ball_pos μ C hδ.1).ne' hfin.ne
  have hconst : IntegrableOn (fun _ : Four => f C) B μ := integrableOn_const hfin.ne
  have hfi : IntegrableOn f B μ := hi.mono_set (Metric.ball_subset_ball hδR.le)
  have he : (∫ P in futureCone,
      ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • f P) =
      (μ.real B)⁻¹ • ∫ P in B, f P ∂μ := by
    have hfun : (fun P => ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • f P) =
        B.indicator (fun P => (μ.real B)⁻¹ • f P) := by
      funext P
      rw [restWeight_sq hδ.1, ← restBall_volume m δ]
      by_cases hP : P ∈ B
      · change B.indicator (fun _ => (μ.real B)⁻¹) P • f P = _
        rw [indicator_of_mem hP, indicator_of_mem hP]
      · change B.indicator (fun _ => (μ.real B)⁻¹) P • f P = _
        rw [indicator_of_notMem hP, indicator_of_notMem hP, zero_smul]
    rw [hfun, integral_indicator Metric.isOpen_ball.measurableSet, Measure.restrict_restrict
      Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hB, integral_smul]
  rw [he, dist_eq_norm]
  have he' : (μ.real B)⁻¹ • (∫ P in B, f P ∂μ) - f C =
      (μ.real B)⁻¹ • ∫ P in B, f P - f C ∂μ := by
    rw [integral_sub hfi hconst, setIntegral_const, smul_sub, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]
  change ‖(μ.real B)⁻¹ • (∫ P in B, f P ∂μ) - f C‖ < ε
  rw [he', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc
    _ ≤ (μ.real B)⁻¹ * ((ε / 2) * μ.real B) := by
      refine mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hfin ?_) (by positivity)
      intro P hP
      rw [← dist_eq_norm]
      exact (hnear ((Metric.mem_ball.mp hP).trans hδs)).le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end QG.Scalar.Scattering
