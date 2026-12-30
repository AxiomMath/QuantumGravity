import QG.Canonical.FirstOrder

/-! Vanishing integrated divergence at the three-dimensional Hölder exponents. -/

noncomputable section
open Filter Metric Set MeasureTheory
open QG.ScalarModel QG.Geometry
open scoped ENNReal Topology

namespace QG.Canonical.Energy

private def radius (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private def cutoff (n : ℕ) : ContDiffBump (0 : Space3) :=
  ⟨radius n, 2 * radius n, radius_pos n, by linarith [radius_pos n]⟩

private theorem eventually_mem_cutoff_ball (x : Space3) :
    ∀ᶠ n : ℕ in atTop, x ∈ ball 0 (radius n) := by
  have h : Tendsto radius atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [h.eventually_gt_atTop ‖x‖] with n hn
  exact mem_ball_zero_iff.mpr hn

private theorem cutoff_dilate (n : ℕ) :
    (⇑(cutoff n) : Function3) = fun x => cutoff 0 ((radius n)⁻¹ • x) := by
  funext x
  simp only [ContDiffBump.apply, cutoff, sub_zero, mul_div_cancel_right₀ _ (radius_pos n).ne']
  norm_num [radius]

private theorem cutoff_partialD_dilate (n : ℕ) (i : Axis) :
    partialD (cutoff n) i = fun x => (radius n)⁻¹ * partialD (cutoff 0) i ((radius n)⁻¹ • x) := by
  rw [cutoff_dilate]
  funext x
  simp only [partialD, fderiv_comp_smul, smul_apply, smul_eq_mul]

private theorem cutoff_partialD_zero {n : ℕ} {x : Space3} (hx : x ∈ ball 0 (radius n))
    (i : Axis) : partialD (cutoff n) i x = 0 := by
  have he := (cutoff n).eventuallyEq_one_of_mem_ball hx
  rw [partialD, (he.fderiv (𝕜 := ℝ)).eq_of_nhds]
  simp

private theorem cutoff_partialD_compact (n : ℕ) (i : Axis) :
    HasCompactSupport (partialD (cutoff n) i) :=
  (cutoff n).hasCompactSupport.fderiv_apply ℝ (axis i)

private theorem cutoff_partialD_cubic (n : ℕ) (i : Axis) :
    (∫ x, ‖partialD (cutoff n) i x‖ ^ (3 : ℕ)) = ∫ x, ‖partialD (cutoff 0) i x‖ ^ (3 : ℕ) := by
  simp_rw [cutoff_partialD_dilate n i, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos n).le),
    mul_pow]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖partialD (cutoff 0) i x‖ ^ (3 : ℕ)) (radius_pos n).le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (radius_pos n).ne', one_pow, one_mul]

private theorem ofReal_three_halves : ENNReal.ofReal (3 / 2 : ℝ) = (3 / 2 : ℝ≥0∞) := by
  norm_num [ENNReal.ofReal_div_of_pos]

private def tail (n : ℕ) (g : Function3) : Function3 := (ball 0 (radius n))ᶜ.indicator g

private theorem tail_integral_tendsto {g : Function3} (hg : MemLp g (3/2) volume) :
    Tendsto (fun n => ∫ x, ‖tail n g x‖ ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
  let F : Function3 := fun x => ‖g x‖ ^ (3 / 2 : ℝ)
  have hF : Integrable F := by
    have hp : (3 / 2 : ℝ≥0∞) ≠ ∞ := by rw [← ofReal_three_halves]; exact ENNReal.ofReal_ne_top
    have h := hg.integrable_norm_rpow (by norm_num) hp
    simpa [F, ← ofReal_three_halves, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 / 2 : ℝ))] using h
  have he (n : ℕ) : (fun x => ‖tail n g x‖ ^ (3 / 2 : ℝ)) = (ball 0 (radius n))ᶜ.indicator F := by
    funext x
    by_cases hx : x ∈ (ball (0 : Space3) (radius n))ᶜ <;>
      simp [tail, F, hx, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  simp_rw [he, integral_indicator measurableSet_ball.compl, setIntegral_compl measurableSet_ball hF]
  have h : Tendsto radius atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hball : Tendsto (fun n => ∫ x in ball 0 (radius n), F x) atTop (𝓝 (∫ x, F x)) :=
    (ball_integral_limit hF).comp h
  simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, F x)).sub hball

private theorem cutoff_pairing_tendsto {g : Function3} (hg : MemLp g (3/2) volume) (i : Axis) :
    Tendsto (fun n => ∫ x, partialD (cutoff n) i x * g x) atTop (𝓝 0) := by
  let C := (∫ x, ‖partialD (cutoff 0) i x‖ ^ (3 : ℕ)) ^ (1 / 3 : ℝ)
  have hpow : Tendsto (fun n => (∫ x, ‖tail n g x‖ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ))
      atTop (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (1 / (3 / 2)) (Or.inr (by norm_num))).tendsto.comp
      (tail_integral_tendsto hg)
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / (3 / 2) : ℝ) ≠ 0)] using ht
  have hlim : Tendsto (fun n => C * (∫ x, ‖tail n g x‖ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ))
      atTop (𝓝 0) := by simpa only [mul_zero] using hpow.const_mul C
  refine squeeze_zero_norm (fun n => ?_) hlim
  have he : (fun x => partialD (cutoff n) i x * g x) =
      fun x => partialD (cutoff n) i x * tail n g x := by
    funext x
    by_cases hx : x ∈ ball (0 : Space3) (radius n)
    · simp only [cutoff_partialD_zero hx, zero_mul]
    · rw [tail, indicator_of_mem (mem_compl hx)]
  have hder : MemLp (partialD (cutoff n) i) 3 volume :=
    (partialD_continuous (cutoff n).contDiff i).memLp_of_hasCompactSupport (cutoff_partialD_compact n i)
  have htail : MemLp (tail n g) (3 / 2) volume := hg.indicator measurableSet_ball.compl.nullMeasurableSet
  have hholder : (3 : ℝ).HolderConjugate (3 / 2) := Real.holderConjugate_iff.mpr (by norm_num)
  calc
    ‖∫ x, partialD (cutoff n) i x * g x‖ ≤ ∫ x, ‖partialD (cutoff n) i x‖ * ‖tail n g x‖ := by
      rw [he]
      simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => partialD (cutoff n) i x * tail n g x)
    _ ≤ C * (∫ x, ‖tail n g x‖ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) := by
      have h := integral_mul_norm_le_Lp_mul_Lq hholder (by simpa using hder)
        (by rw [ofReal_three_halves]; exact htail)
      simp only [Real.rpow_ofNat, cutoff_partialD_cubic n i] at h
      exact h

theorem divergence_zero_memLp {w : Vector3} (hc : Current w)
    (hw : ∀ i, MemLp (w i) (3/2) volume) (hd : Integrable (divergence w)) :
    (∫ x, divergence w x) = 0 := by
  have hleft : Tendsto (fun n => ∫ x, cutoff n x * divergence w x) atTop (𝓝 (∫ x, divergence w x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖divergence w x‖)
      (.of_forall fun n => (cutoff n).continuous.aestronglyMeasurable.mul hd.aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun x => ?_) hd.norm (.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg ((cutoff n).nonneg' x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff n).le_one
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_cutoff_ball x] with n hn
      rw [(cutoff n).one_of_mem_closedBall (ball_subset_closedBall hn), one_mul]
  have hright : Tendsto (fun n => -(∑ i, ∫ x, partialD (cutoff n) i x * w i x)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, neg_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => cutoff_pairing_tendsto (hw i) i)).neg
  apply tendsto_nhds_unique hleft (hright.congr fun n => ?_)
  rw [(divergence_ibp hc (cutoff n).contDiff (cutoff n).hasCompactSupport).2, integral_finsetSum]
  intro i _
  exact ((partialD_continuous (cutoff n).contDiff i).mul (hc i).continuous).integrable_of_hasCompactSupport
    (cutoff_partialD_compact n i).mul_right

theorem divergence_zero_mul_memLp {f : Function3} {v : Vector3}
    (hf : MemLp f 6 volume) (hv : ∀ i, MemLp (v i) 2 volume)
    (hc : Current (fun i x => f x * v i x))
    (hd : Integrable (divergence (fun i x => f x * v i x))) :
    (∫ x, divergence (fun i y => f y * v i y) x) = 0 := by
  have h : Real.HolderTriple 6 2 (3 / 2) := by rw [Real.holderTriple_iff]; norm_num
  let : ENNReal.HolderTriple 6 2 (3 / 2) := by
    simpa [ofReal_three_halves] using h.ennrealOfReal
  exact divergence_zero_memLp hc (fun i => hf.fun_mul (hv i)) hd

end QG.Canonical.Energy
