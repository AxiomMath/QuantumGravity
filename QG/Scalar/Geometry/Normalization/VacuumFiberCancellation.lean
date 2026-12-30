import QG.Scalar.Geometry.Normalization.VacuumLineFactor
import QG.Scalar.Geometry.Normalization.VacuumOddKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Signed source cancellation on a single fiber with an isolated quartic
zero in the support of the test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

/-- A compactly tested single zero gives signed source cancellation.
The orders four, three and two apply to the scalar profile, its first
derivative component, and its Laplacian, respectively. -/
theorem tendsto_quartic_source_of_unique_test_zero
    {f g L φ : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 3 g) (hL : ContDiff ℝ 2 L)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (h₄ : 0 < iteratedDeriv 4 f 0) (hfjet : ∀ k < 4, iteratedDeriv k f 0 = 0)
    (hgjet : ∀ k < 3, iteratedDeriv k g 0 = 0) (hLjet : ∀ k < 2, iteratedDeriv k L 0 = 0)
    (h₀ : 0 ∈ tsupport φ) (hpos : ∀ t ∈ tsupport φ, t ≠ 0 → 0 < f t)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) :
    Tendsto (fun n => ∫ t : ℝ, (r n)^4 * g t * L t * φ t /
      (√(f t + (r n)^4))^5) atTop (𝓝 0) := by
  obtain ⟨A, _, hA, hA₀, heqA⟩ := exists_taylor_factor_at_zero (by decide : 0 < 4) hf hfjet
  obtain ⟨G, _, hG, _, heqG⟩ := exists_taylor_factor_at_zero (by decide : 0 < 3) hg hgjet
  obtain ⟨Q, _, hQ, _, heqQ⟩ := exists_taylor_factor_at_zero (by decide : 0 < 2) hL hLjet
  have hAp (t : ℝ) (ht : t ∈ tsupport φ) : 0 < A t := by
    by_cases htz : t = 0
    · rw [htz, hA₀]
      positivity
    · have hf' := hpos t ht htz
      rw [heqA] at hf'
      exact (mul_pos_iff_of_pos_left (pow_pos (abs_pos.mpr htz) 4)).1 (by
        simpa only [show |t|^4 = t^4 from (by decide : Even 4).pow_abs t] using hf')
  obtain ⟨t, ht, hmin⟩ := hφc.exists_isMinOn ⟨0, h₀⟩ hA.continuousOn
  let c := A t
  have hc : 0 < c := hAp t ht
  let A' (s : ℝ) := max c (A s)
  have hA' : Continuous A' := continuous_const.max hA
  let B (s : ℝ) := G s * Q s * φ s
  have hB : Continuous B := (hG.mul hQ).mul hφ
  have hBc : HasCompactSupport B := hφc.mul_left
  obtain ⟨M, hM⟩ := hBc.exists_bound_of_continuous hB
  refine (tendsto_integral_regularized_quarticSource hA'.measurable hB.measurable
    hA'.continuousAt hB.continuousAt hc (fun _ => le_max_left ..) hM hr hrp).congr fun n => ?_
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ tsupport φ
  · have ha : A' s = A s := max_eq_right (hmin hs)
    rw [ha, heqA s, heqG s, heqQ s]
    dsimp only [B]
    congr 1
    ring
  · simp [B, image_eq_zero_of_notMem_tsupport hs]

/-- Without a zero on the compact support, the source tends to zero
directly by continuity and an integrable compact bound. -/
theorem tendsto_quartic_source_of_positive_test_support
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {f g L φ : E → ℝ} (hf : Continuous f) (hg : Continuous g) (hL : Continuous L)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hpos : ∀ t ∈ tsupport φ, 0 < f t)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) :
    Tendsto (fun n => ∫ t : E, (r n)^4 * g t * L t * φ t /
      (√(f t + (r n)^4))^5 ∂μ) atTop (𝓝 0) := by
  by_cases hne : (tsupport φ).Nonempty
  swap
  · have hz (t : E) : φ t = 0 := image_eq_zero_of_notMem_tsupport fun ht => hne ⟨t, ht⟩
    simp only [hz, mul_zero, zero_div, integral_zero, tendsto_const_nhds]
  obtain ⟨t, ht, hmin⟩ := hφc.exists_isMinOn hne hf.continuousOn
  let c := f t
  have hc : 0 < c := hpos t ht
  let B (s : E) := g s * L s * φ s
  have hB : Continuous B := (hg.mul hL).mul hφ
  have hBc : HasCompactSupport B := hφc.mul_left
  let F (n : ℕ) (s : E) := (r n)^4 * B s / (√(f s + (r n)^4))^5
  have hbI : Integrable (fun s => ‖B s‖ / (√c)^5) μ :=
    (hB.integrable_of_hasCompactSupport hBc).norm.div_const _
  have hR : ∀ᶠ n in atTop, (r n)^4 ≤ 1 := by
    apply (hr.pow 4).eventually (Iio_mem_nhds ?_) |>.mono fun _ hy => hy.le
    norm_num
  have hD (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((continuous_const.mul hB).measurable.div
      ((Real.continuous_sqrt.comp (hf.add continuous_const)).pow 5).measurable)).aestronglyMeasurable
  have hDom : ∀ᶠ n in atTop, ∀ᵐ s ∂μ, ‖F n s‖ ≤ ‖B s‖ / (√c)^5 := by
    filter_upwards [hR] with n hn
    filter_upwards with s
    by_cases hs : s ∈ tsupport φ
    swap
    · have hzero : B s = 0 := by simp [B, image_eq_zero_of_notMem_tsupport hs]
      simp [F, hzero]
    have he : √c ≤ √(f s + (r n)^4) :=
      Real.sqrt_le_sqrt ((hmin hs).trans (le_add_of_nonneg_right (by positivity)))
    dsimp only [F]
    rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (hrp n).le,
      norm_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ (norm_nonneg _)
      (mul_le_of_le_one_left (norm_nonneg _) hn)
      (pow_pos (Real.sqrt_pos_of_pos hc) _)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) he _)
  have hlim (s : E) : Tendsto (fun n => F n s) atTop (𝓝 0) := by
    by_cases hs : s ∈ tsupport φ
    swap
    · have hzero : B s = 0 := by simp [B, image_eq_zero_of_notMem_tsupport hs]
      simp only [F, hzero, mul_zero, zero_div, tendsto_const_nhds]
    have hpow := hr.pow 4
    rw [zero_pow (by decide : (4 : ℕ) ≠ 0)] at hpow
    have harg := hpow.const_add (f s)
    rw [add_zero] at harg
    have hden := (Real.continuous_sqrt.continuousAt.tendsto.comp harg).pow 5
    have hnum := hpow.mul_const (B s)
    rw [zero_mul] at hnum
    have hcombine := hnum.div hden (pow_ne_zero _ (Real.sqrt_pos_of_pos (hpos s hs)).ne')
    rw [zero_div] at hcombine
    exact hcombine
  have ht := tendsto_integral_filter_of_dominated_convergence _ (.of_forall hD) hDom hbI
    (.of_forall hlim)
  simp only [integral_zero] at ht
  refine ht.congr fun n => integral_congr_ae (.of_forall fun s => ?_)
  dsimp only [F, B]
  ring

end QG.Scalar.Geometry
