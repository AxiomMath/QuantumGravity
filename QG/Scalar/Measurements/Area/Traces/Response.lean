import QG.Scalar.Measurements.Area.Traces.Average

/-! Continuity of the physical tensor read, including its normalized
limit at the vertex. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Sky.Observer

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Barriers
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
set_option maxHeartbeats 750000

variable {c : Constants} {I : Band} {z w : Amp} {t R : ℝ}

private theorem weights (j : ModeIndex) :
    ∃ K ≥ (0 : ℝ), ∀ n : Angle, (∑ i : Axis, ∑ b : Axis,
      ‖tensorHarmonic modes j n.val i b‖) ≤ K ∧ ∑ b : Axis, ‖weight j b n‖ ≤ K := by
  have hS : Continuous (fun n : Angle =>
      ∑ i : Axis, ∑ b : Axis, ‖tensorHarmonic modes j n.val i b‖) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => (harmonic_continuous j i b).norm
  have hW : Continuous (fun n : Angle => ∑ b, ‖weight j b n‖) :=
    continuous_finsetSum _ fun b _ => (weight_continuous j b).norm
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn (hS.max hW).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun n => max_le_iff.mp ?_⟩
  exact ((le_abs_self _).trans (hK n (mem_univ n))).trans (le_max_left _ _)

private theorem dot_difference {S : Mat3} {p : Four} {K M : ℝ} (hM : 0 ≤ M)
    (hK : ∑ i, ∑ b, ‖S i b‖ ≤ K)
    (h : ∀ i b, ‖freeMetricEntry c z p i b - freeMetricEntry c w p i b‖ ≤ M) :
    ‖metricDot c z p S - metricDot c w p S‖ ≤ M * K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK hM)
  simp only [metricDot, dot3,Matrix.of_apply,← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (h i b) (norm_nonneg _)

private theorem weighted_bound (j : ModeIndex) (n : Angle) {K M : ℝ} (hM : 0 ≤ M)
    (hK : ∑ b, ‖weight j b n‖ ≤ K) {u : Axis → ℝ} (hu : ∀ b, ‖u b‖ ≤ M) :
    ‖∑ b, weight j b n * u b‖ ≤ K * M := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hK hM))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun b _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu b) (norm_nonneg _)

private theorem readout_difference (c : Constants) (I : Band) (j : ModeIndex) (hR : 0 < R) :
    ∃ M ≥ (0 : ℝ), ∀ {z w : Amp} (o : Observer c I z) (q : Observer c I w),
      ∀ t ∈ Icc 0 R, ∀ n : Angle, ‖o.readout j t n - q.readout j t n‖ ≤ M * error c z w := by
  obtain ⟨K,hK,hKW⟩ := weights j
  obtain ⟨C,hC,h⟩ := field_bound c I
  obtain ⟨D,hD,h'⟩ := drift_bound c I hR
  refine ⟨2*K*(C+D),by positivity,fun {z w} o q t ht n => ?_⟩
  have hF := error_nonneg c z w
  have hDot (p : Four) := dot_difference (mul_nonneg hC.le hF) (hKW n).1 (h o q n p).1
  have hL : ‖o.direct j t n - q.direct j t n‖ ≤
      C * error c z w * K + C * error c z w * K := by
    unfold direct
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hDot _) (hDot _))
  have hD' (b : Axis) : ‖o.drift n b t / t - q.drift n b t / t‖ ≤ D * error c z w := by
    rcases ht.1.eq_or_lt with ht₀|ht₀
    · simp [← ht₀,mul_nonneg hD.le hF]
    rw [← sub_div,norm_div,Real.norm_of_nonneg ht.1,div_le_iff₀ ht₀]
    exact h' o q n b t ht
  have hW := weighted_bound j n (mul_nonneg hD.le hF) (hKW n).2 hD'
  unfold readout
  rw [sub_sub_sub_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hL,hW]

theorem response_limit {a : ℕ → Amp} (o : Observer c I z) (hq : ∀ k, Annular (a k))
    (h : Tendsto (fun k => error c (a k) z) atTop (𝓝 0)) (j : ModeIndex) :
    RayLimit (fun k => (flatObserver c I (hq k)).response j) (o.response j) := by
  refine ⟨?_, ?_⟩
  · intro k
    have hc := Cone.matchedSky_tensorRadiusStrain_continuousOn (hq k)
      (flat_rays c I (hq k)) modes j
    apply hc.congr
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with ht' | ht'
    · simp [← ht',response]
    exact response_flat c I (hq k) j ht'
  intro R hR
  obtain ⟨M,hM,hb⟩ := readout_difference c I j hR
  have hl : Tendsto (fun k =>
      R * (M * error c (a k) z * (solid univ).toReal) / ‖c.kappa‖) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_div] using
      (((h.const_mul M).mul_const (solid univ).toReal).const_mul R).div_const ‖c.kappa‖
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with k hk
  intro t ht
  rw [dist_comm,dist_eq_norm,response,response,← sub_div,← mul_sub,
    ← integral_sub ((flatObserver c I (hq k)).readout_integrable j ht.1) (o.readout_integrable j ht.1),
    norm_div,norm_mul,Real.norm_of_nonneg ht.1]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul ht.2 ?_ (norm_nonneg _) hR.le) (norm_nonneg _)) hk
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (hb (flatObserver c I (hq k)) o t ht))

theorem readout_tip (o : Observer c I z) (j : ModeIndex) (n : Angle) :
    Tendsto (fun t => o.readout j t n) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun t => o.direct j t n) (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun t => o.direct j t n) :=
      (o.direct_continuous j).comp (f := fun t => (t,n)) (continuous_id'.prodMk continuous_const)
    have hv := ht.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [direct,line,zero_smul,add_zero,sub_self] using hv
  have he := tendsto_finsetSum Finset.univ fun b _ => (o.drift_tip n b).const_mul (weight j b n)
  simpa only [readout,mul_zero,Finset.sum_const_zero,sub_zero] using hd.sub (he.const_mul 2)

theorem response_tip (o : Observer c I z) (j : ModeIndex) :
    Tendsto (fun t => o.response j t / t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,hK,hKW⟩ := weights j
  obtain ⟨C,hC⟩ := o.drift_domination
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := Angle))).exists_bound_of_continuousOn (o.direct_continuous j).continuousOn
  have hN : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (n : Angle) :
      ‖o.readout j t n‖ ≤ A + 2 * (K * max C 0) := by
    refine (norm_sub_le _ _).trans (add_le_add (hA (x := (t,n))
      ⟨Ioc_subset_Icc_self ht,mem_univ _⟩) ?_)
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (weighted_bound j n (le_max_right C 0) (hKW n).2
      (fun b => (hC n b t ht).trans (le_max_left _ _))) (by norm_num)
  have hl : Tendsto (fun t => ∫ n, o.readout j t n ∂solid) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := solid) (G := ℝ)]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => A + 2 * (K * max C 0))
      (hN.mono fun _ ht => (o.readout_continuous j ht.1.le).aestronglyMeasurable)
      (hN.mono fun t ht => ae_of_all _ (hb t ht)) (integrable_const _)
      (ae_of_all _ (o.readout_tip j))
  have h' := hl.div_const c.kappa
  rw [zero_div] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [response,div_right_comm,mul_div_cancel_left₀ _ (show 0 < t from ht).ne']

end QG.Scalar.Measurements.Area.Sky.Observer
