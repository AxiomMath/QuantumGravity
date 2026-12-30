import QG.Scalar.Fields.Occupation.GuardDiagonals

/-! The bounded smooth guard on the same sector spectrum as the sharp mask. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel BH Boson Recognition

theorem step_bounds {f : ℝ → ℝ} {lo hi : ℝ} (hf : step f lo hi) (t : ℝ) :
    0 ≤ f t ∧ f t ≤ 1 := by
  constructor
  · rw [← hf.2.2.2.1 (min t lo) (min_le_right _ _)]
    exact hf.2.2.1 (min_le_left _ _)
  · rw [← hf.2.2.2.2 (max t hi) (le_max_right _ _)]
    exact hf.2.2.1 (le_max_left _ _)

private theorem unit_interval_mul {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x * y ∧ x * y ≤ 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa using hy.2)⟩

def smoothSymbol (base J : ℝ) (b : Guard.Steps) (p : GuardData) : ℝ :=
  b.floor (p.1 / base) * (1 - b.ratio (Real.log (1 + p.2.1) / Real.log p.1)) *
    (1 - b.momentum (1000 * ‖p.2.2.1‖ * Real.log p.1 / p.1)) * b.square (p.2.2.2 / J)

private theorem smoothSymbol_measurable (base J : ℝ) (b : Guard.Steps) :
    Measurable (smoothSymbol base J b) := by
  have hf : Measurable b.floor := (b.support.1.2.1 0).continuous.measurable
  have hr : Measurable b.ratio := (b.support.2.1.2.1 0).continuous.measurable
  have hm : Measurable b.momentum := (b.support.2.2.1.2.1 0).continuous.measurable
  have hs : Measurable b.square := (b.support.2.2.2.1.2.1 0).continuous.measurable
  unfold smoothSymbol
  fun_prop

theorem smoothSymbol_bounds (base J : ℝ) (b : Guard.Steps) (p : GuardData) :
    0 ≤ smoothSymbol base J b p ∧ smoothSymbol base J b p ≤ 1 := by
  have hf := step_bounds b.support.1 (p.1 / base)
  obtain ⟨hr₀, hr₁⟩ := step_bounds b.support.2.1 (Real.log (1 + p.2.1) / Real.log p.1)
  obtain ⟨hm₀, hm₁⟩ := step_bounds b.support.2.2.1 (1000 * ‖p.2.2.1‖ * Real.log p.1 / p.1)
  have hs := step_bounds b.support.2.2.2.1 (p.2.2.2 / J)
  have hfr := unit_interval_mul hf ⟨sub_nonneg.mpr hr₁, sub_le_self 1 hr₀⟩
  have hfrm := unit_interval_mul hfr ⟨sub_nonneg.mpr hm₁, sub_le_self 1 hm₀⟩
  exact unit_interval_mul hfrm hs

variable {H : Hilbert} (c : Constants) (s : Schedule) (base J : ℝ) (b : Guard.Steps)

theorem measurable_smooth (n : ℕ) : Measurable (Guard.smooth c s base J b : Shell n → ℝ) :=
  (smoothSymbol_measurable base J b).comp ((guardObservable c s).measurable n)

theorem smooth_bounds {n : ℕ} (k : Shell n) :
    0 ≤ Guard.smooth c s base J b k ∧ Guard.smooth c s base J b k ≤ 1 :=
  smoothSymbol_bounds base J b ((guardObservable c s).value n k)

private theorem smoothSymbol_value (n : ℕ) (k : Shell n) :
    smoothSymbol base J b ((guardObservable c s).value n k) = Guard.smooth c s base J b k := rfl

private theorem guardRatio_nonneg {n : ℕ} (k : Shell n) : 0 ≤ Guard.B c k := by
  unfold Guard.B sumEnergy
  refine Finset.sum_nonneg fun i _ => ?_
  have hi : 0 ≤ rounded (frequency c (k i)) := rounded_nonneg (by
    unfold frequency Constants.length
    positivity)
  positivity

theorem smooth_support (hbase : 1 < base) (hJ : 0 < J) {n : ℕ} (k : Shell n)
    (hk : Guard.smooth c s base J b k ≠ 0) : Guard.sharp c s base J k := by
  have hb : 0 < base := zero_lt_one.trans hbase
  let a := Guard.A c k
  change b.floor (a / base) * (1 - b.ratio (Real.log (1 + Guard.B c k) / Real.log a)) *
    (1 - b.momentum (1000 * ‖c.length • (∑ i, k i)‖ * Real.log a / a)) *
    b.square (Guard.square c s k / J) ≠ 0 at hk
  have ha : base < a := by
    apply lt_of_not_ge
    intro h
    exact hk (by rw [b.support.1.2.2.2.1 _ ((div_le_one hb).mpr h), zero_mul, zero_mul, zero_mul])
  have ha₁ := hbase.trans ha
  have ha₀ := zero_lt_one.trans ha₁
  have hl := Real.log_pos ha₁
  have hr : Real.log (1 + Guard.B c k) / Real.log a < 3 / 4 := by
    apply lt_of_not_ge
    intro h
    exact hk (by rw [b.support.2.1.2.2.2.2 _ h, sub_self, mul_zero, zero_mul, zero_mul])
  have hm : 1000 * ‖c.length • (∑ i, k i)‖ * Real.log a / a < 1 := by
    apply lt_of_not_ge
    intro h
    exact hk (by rw [b.support.2.2.1.2.2.2.2 _ h, sub_self, mul_zero, zero_mul])
  have hs : 1 < Guard.square c s k / J := by
    apply lt_of_not_ge
    intro h
    exact hk (by rw [b.support.2.2.2.1.2.2.2.1 _ h, mul_zero])
  refine ⟨ha.le, ?_, ?_, ?_⟩
  · have hB := guardRatio_nonneg c k
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos ha₀ _)).mp
    rw [Real.log_rpow ha₀]
    exact ((div_lt_iff₀ hl).mp hr).le
  · apply (le_div_iff₀ (mul_pos (by norm_num) hl)).mpr
    have h := ((div_lt_iff₀ ha₀).mp hm).le
    simpa only [one_mul, mul_comm, mul_left_comm, mul_assoc] using h
  · simpa only [one_mul] using ((lt_div_iff₀ hJ).mp hs).le

theorem smoothSymbol_borel :
    IsBoundedBorel (fun p : GuardData => (smoothSymbol base J b p : ℂ)) := by
  refine ⟨(smoothSymbol_measurable base J b).complex_ofReal, 1, fun p => ?_⟩
  obtain ⟨hp₀, hp₁⟩ := smoothSymbol_bounds base J b p
  rwa [Complex.norm_real, Real.norm_of_nonneg hp₀]

variable (S : Sectors H)

/-- The smooth guard multiplier before the triple spectral switch. -/
def smoothMask : Op H :=
  ((guardObservable c s).spectral S).bounded (fun p => (smoothSymbol base J b p : ℂ))

theorem smoothMask_wave (v : H.E) (n : ℕ) : ∀ᵐ k ∂volume,
    S.wave n (smoothMask c s base J b S v) k = Guard.smooth c s base J b k • S.wave n v k := by
  filter_upwards [(guardObservable c s).spectral_bounded S (smoothSymbol_borel base J b) n v]
    with k hk
  rw [smoothSymbol_value] at hk
  exact hk

theorem smoothMask_selfAdjoint : IsSelfAdjoint (smoothMask c s base J b S) := by
  change (smoothMask c s base J b S).adjoint = smoothMask c s base J b S
  unfold smoothMask
  rw [boundedAdj _ (smoothSymbol_borel base J b)]
  congr 1
  funext p
  simp

theorem sharpProjection_mul_smoothMask (hbase : 1 < base) (hJ : 0 < J) :
    sharpProjection c s base J S * smoothMask c s base J b S = smoothMask c s base J b S := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [sharpProjection_wave c s base J S (smoothMask c s base J b S v) n,
    smoothMask_wave c s base J b S v n] with k hk hs
  rw [mul_apply_eq_comp, hk]
  by_cases h : Guard.sharp c s base J k
  · simp [h]
  · have hz : Guard.smooth c s base J b k = 0 :=
      not_ne_iff.mp fun hn => h (smooth_support c s base J b hbase hJ k hn)
    simp [h, hs, hz]

end QG.Scalar.Fields
