import QG.Canonical.Scattering

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

variable {K : Type} [NormedAddCommGroup K]

private theorem slice_hasCompactSupport (g : Four × K → ℝ) (hs : HasCompactSupport g) (p : Four) :
    HasCompactSupport (fun k => g (p, k)) := by
  have hK := hs.image continuous_snd
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro k hk
  exact ⟨(p, k), subset_tsupport g hk, rfl⟩

variable [MeasurableSpace K] [BorelSpace K]

private theorem continuous_slice_integral (ν : Measure K) [ν.IsAddHaarMeasure]
    (g : Four × K → ℝ) (hg : Continuous g) (hs : HasCompactSupport g) :
    Continuous (fun p : Four => ∫ k, g (p, k) ∂ν) := by
  let S := Prod.snd '' tsupport g
  have hS : IsCompact S := hs.image continuous_snd
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg
  have hdom : Integrable (S.indicator (fun _ => C)) ν :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.isClosed.measurableSet
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom ?_
  · exact Eventually.of_forall fun p' => (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro p'
    apply Eventually.of_forall
    intro k
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem hk]
      exact hC (p', k)
    · rw [Set.indicator_of_notMem hk]
      have hz : g (p', k) = 0 := by
        by_contra hn
        exact hk ⟨(p', k), subset_tsupport g hn, rfl⟩
      rw [hz, norm_zero]
  · exact Eventually.of_forall fun k => (hg.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem delta_product_limit_pos (ν : Measure K) [ν.IsAddHaarMeasure]
    (g : Four × K → ℝ) (hg : Continuous g) (hs : HasCompactSupport g)
    (hnonneg : ∀ z, 0 ≤ g z) (k₀ : K) (hpos : 0 < g (0, k₀)) :
    0 < ∫ k, g (0, k) ∂ν :=
  (hg.comp (continuous_const.prodMk continuous_id)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (slice_hasCompactSupport g hs 0) (fun k => hnonneg (0, k)) hpos.ne'

variable [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- The delta-weighted product is integrable for every radius. -/
theorem delta_product_integrable (ν : Measure K) [ν.IsAddHaarMeasure]
    (g : Four × K → ℝ) (hg : Continuous g) (hs : HasCompactSupport g) (ε : ℝ) :
    Integrable (fun z => g z * deltaApprox ε z.1) ((volume : Measure Four).prod ν) := by
  let S : Set (Four × K) := Prod.fst ⁻¹' Metric.ball (0 : Four) ε
  have hS : MeasurableSet S := measurable_fst Metric.isOpen_ball.measurableSet
  have hi := (hg.integrable_of_hasCompactSupport (μ := (volume : Measure Four).prod ν) hs).mul_const
    ((volume : Measure Four).real (Metric.ball 0 ε))⁻¹
  convert hi.indicator hS using 1
  ext z
  by_cases hz : z ∈ S
  · have hb : z.1 ∈ Metric.ball (0 : Four) ε := hz
    simp only [deltaApprox, ite_eq_left (mem_ball_zero_iff.mp hb), Set.indicator_of_mem hz]
  · have hb : z.1 ∉ Metric.ball (0 : Four) ε := hz
    have hn : ¬ ‖z.1‖ < ε := fun h => hb (mem_ball_zero_iff.mpr h)
    simp only [deltaApprox, ite_eq_right hn, Set.indicator_of_notMem hz, mul_zero]

/-- The normalized ball weight evaluates the first variable at zero
in the limit, with the second variable integrated against Haar measure. -/
theorem delta_product_limit (ν : Measure K) [ν.IsAddHaarMeasure]
    (g : Four × K → ℝ) (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun ε => ∫ z, g z * deltaApprox ε z.1 ∂((volume : Measure Four).prod ν))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ k, g (0, k) ∂ν)) := by
  let μ : Measure Four := volume
  let F (p : Four) := ∫ k, g (p, k) ∂ν
  have hF : Continuous F := continuous_slice_integral ν g hg hs
  have hFi : Integrable F μ :=
    (hg.integrable_of_hasCompactSupport (μ := μ.prod ν) hs).integral_prod_left
  have havg (ε : ℝ) : (∫ z, g z * deltaApprox ε z.1 ∂μ.prod ν) =
      (μ.real (Metric.ball 0 ε))⁻¹ * ∫ p in Metric.ball 0 ε, F p ∂μ := by
    rw [integral_prod _ (delta_product_integrable ν g hg hs ε)]
    simp only [integral_mul_const]
    rw [← integral_const_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change F p * deltaApprox ε p =
        (Metric.ball (0 : Four) ε).indicator (fun p => (μ.real (Metric.ball 0 ε))⁻¹ * F p) p
      by_cases hp : p ∈ Metric.ball (0 : Four) ε
      · rw [deltaApprox, ite_eq_left (mem_ball_zero_iff.mp hp), Set.indicator_of_mem hp]
        exact mul_comm _ _
      · have hn : ¬ ‖p‖ < ε := fun h => hp (mem_ball_zero_iff.mpr h)
        rw [deltaApprox, ite_eq_right hn, Set.indicator_of_notMem hp, mul_zero]
  change Tendsto (fun ε => ∫ z, g z * deltaApprox ε z.1 ∂μ.prod ν) (𝓝[>] (0 : ℝ)) (𝓝 (F 0))
  rw [Metric.tendsto_nhds]
  intro t ht
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := (0 : Four))) (t / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  let B := Metric.ball (0 : Four) ε
  have hfinite : μ B < ∞ := measure_ball_lt_top
  have hpos : 0 < μ.real B := ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 hε.1).ne' hfinite.ne
  have hconst : IntegrableOn (fun _ : Four => F 0) B μ := integrableOn_const hfinite.ne
  rw [havg ε]
  change dist ((μ.real B)⁻¹ * ∫ p in B, F p ∂μ) (F 0) < t
  have hdist : dist ((μ.real B)⁻¹ * ∫ p in B, F p ∂μ) (F 0) =
      (μ.real B)⁻¹ * ‖∫ p in B, F p - F 0 ∂μ‖ := calc
    _ = ‖(μ.real B)⁻¹ * (∫ p in B, F p ∂μ) - F 0‖ := dist_eq_norm _ _
    _ = ‖(μ.real B)⁻¹ * ∫ p in B, F p - F 0 ∂μ‖ := by
      rw [integral_sub hFi.integrableOn hconst, setIntegral_const, smul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hpos.ne']
    _ = _ := by rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [hdist]
  calc
    _ ≤ (μ.real B)⁻¹ * ((t / 2) * μ.real B) := by
      refine mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hfinite ?_)
        (inv_nonneg.mpr hpos.le)
      intro p hp
      rw [← dist_eq_norm]
      exact (hnear ((Metric.mem_ball.mp hp).trans hε.2)).le
    _ = t / 2 := by rw [mul_comm (t / 2), inv_mul_cancel_left₀ hpos.ne']
    _ < t := by linarith

end QG.Scalar.Scattering
