import QG.Canonical.BlackHoles.NumberRows
import QG.Scalar.Fields.Occupation.Rounding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Concrete smooth count switches and the rounded number rows. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Fields
open ScalarModel BH

private def intervalStep (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private theorem intervalStep_spec {a b : ℝ} (hab : a < b) :
    step (intervalStep a b) a b := by
  have hden := sub_pos.mpr hab
  refine ⟨hab, fun _ => Real.smoothTransition.contDiff.comp (by fun_prop),
    Real.smoothTransition.monotone.comp ?_, ?_, ?_⟩
  · intro u v huv
    exact div_le_div_of_nonneg_right (sub_le_sub_right huv a) hden.le
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hden.le)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hden).mpr (by simpa only [one_mul] using sub_le_sub_right ht a))

private theorem r_pos (j : ℕ) : 0 < r j := by
  unfold r
  positivity

private theorem r_succ (j : ℕ) : r (j + 1) = 2 * r j := by
  unfold r
  rw [pow_succ, mul_comm]

private theorem countStep_spec (j : ℕ) :
    step (intervalStep (r j) (r (j + 1))) (r j) (r (j + 1)) :=
  intervalStep_spec (by linarith [r_succ j, r_pos j])

private def countAngle (j : ℕ) (t : ℝ) : ℝ :=
  Real.pi * intervalStep (r j) (r (j + 1)) t / 2

private theorem countAngle_smooth (j m : ℕ) : ContDiff ℝ m (countAngle j) := by
  unfold countAngle
  exact (contDiff_const.mul ((countStep_spec j).2.1 m)).div_const 2

private theorem countAngle_zero (j : ℕ) {t : ℝ} (ht : t ≤ r j) :
    countAngle j t = 0 := by
  simp only [countAngle, (countStep_spec j).2.2.2.1 t ht, mul_zero, zero_div]

private theorem countAngle_full (j : ℕ) {t : ℝ} (ht : r (j + 1) ≤ t) :
    countAngle j t = Real.pi / 2 := by
  simp only [countAngle, (countStep_spec j).2.2.2.2 t ht, mul_one]

private def dyadicCount (j : ℕ) (t : ℝ) : ℝ :=
  Real.sin (countAngle j t) * Real.cos (countAngle (j + 1) t)

private theorem dyadicCount_smooth (j m : ℕ) : ContDiff ℝ m (dyadicCount j) :=
  (Real.contDiff_sin.comp (countAngle_smooth j m)).mul
    (Real.contDiff_cos.comp (countAngle_smooth (j + 1) m))

private theorem dyadicCount_support (j : ℕ) :
    tsupport (dyadicCount j) ⊆ Set.Icc (r (j + 1) / 2) (2 * r (j + 1)) := by
  rw [← r_succ (j + 1), show r (j + 1) / 2 = r j by rw [r_succ]; ring]
  apply closure_minimal _ isClosed_Icc
  intro t ht
  rw [Function.mem_support] at ht
  constructor
  · by_contra! h
    exact ht (by simp only [dyadicCount, countAngle_zero j h.le, Real.sin_zero, zero_mul])
  · by_contra! h
    exact ht (by simp only [dyadicCount, countAngle_full (j + 1) h.le, Real.cos_pi_div_two, mul_zero])

private theorem dyadicCount_sq (j : ℕ) (t : ℝ) :
    dyadicCount j t ^ 2 = Real.sin (countAngle j t) ^ 2 - Real.sin (countAngle (j + 1) t) ^ 2 := by
  by_cases hj : t ≤ r (j + 1)
  · simp only [dyadicCount, countAngle_zero (j + 1) hj, Real.sin_zero,
      Real.cos_zero, mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  · simp only [dyadicCount, countAngle_full j (le_of_not_ge hj), Real.sin_pi_div_two, one_mul,
      one_pow]
    linarith [Real.sin_sq_add_cos_sq (countAngle (j + 1) t)]

private theorem dyadicCount_partition (t : ℝ) (ht : 2 ≤ t) :
    HasSum (fun j => (dyadicCount j t)^2) 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  change t < r N at hN
  have hsum : (∑ j ∈ Finset.range N, dyadicCount j t ^ 2) = 1 := by
    simp_rw [dyadicCount_sq]
    rw [Finset.sum_range_sub']
    have hstart : r (0 + 1) ≤ t := by simpa [r] using ht
    simp only [countAngle_full 0 hstart, countAngle_zero N hN.le, Real.sin_pi_div_two,
      Real.sin_zero, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  rw [← hsum]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hNj : N ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
  have hle : t ≤ r j :=
    hN.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hNj)
  simp only [dyadicCount, countAngle_zero j hle, Real.sin_zero, zero_mul,
    zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- Smooth switches with the thresholds specified by the sharp guard. -/
def guardSteps : Guard.Steps where
  floor := intervalStep 1 2
  ratio := intervalStep (1 / 2) (3 / 4)
  momentum := intervalStep (1 / 2) 1
  square := intervalStep 1 2
  triple := intervalStep 1 2
  number := intervalStep 1 2
  support := ⟨intervalStep_spec (by norm_num), intervalStep_spec (by norm_num),
    intervalStep_spec (by norm_num), intervalStep_spec (by norm_num),
    intervalStep_spec (by norm_num), intervalStep_spec (by norm_num)⟩
  counts := dyadicCount
  dyadic := ⟨fun j => ⟨dyadicCount_smooth j, dyadicCount_support j⟩, dyadicCount_partition⟩

theorem guardSteps_count_center (j : ℕ) : guardSteps.counts j (r (j + 1)) = 1 := by
  change dyadicCount j (r (j + 1)) = 1
  simp only [dyadicCount, countAngle_full j le_rfl, countAngle_zero (j + 1) le_rfl,
    Real.sin_pi_div_two, Real.cos_zero, mul_one]

private def numberProfileAngle (b : Guard.Steps) (n : ℕ) (a : ℝ) : ℝ :=
  Real.pi * b.number (n / (1 + a)^6) / 2

/-- The number-row multiplier as a function of the scalar rounded energy. -/
def numberRowProfile (b : Guard.Steps) (n : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => Real.cos (numberProfileAngle b n a)
  | j + 1 => Real.sin (numberProfileAngle b n a) * b.counts j n

theorem numberRow_eq_profile (c : Constants) (b : Guard.Steps) {n : ℕ} (k : Shell n) (j : ℕ) :
    Guard.numberRow c b k j = numberRowProfile b n (Guard.A c k) j := by
  cases j <;> rfl

theorem numberRowProfile_smooth (b : Guard.Steps) (n j m : ℕ) :
    ContDiffOn ℝ m (fun a => numberRowProfile b n a j) (Set.Ioi (-1)) := by
  have hden : ContDiff ℝ m (fun a : ℝ => (1 + a)^6) := by fun_prop
  have hratio : ContDiffOn ℝ m (fun a : ℝ => n / (1 + a)^6) (Set.Ioi (-1)) :=
    contDiffOn_const.div hden.contDiffOn (fun a ha => pow_ne_zero 6 (by
      have ha' : (-1 : ℝ) < a := ha
      linarith))
  have hnumber := b.support.2.2.2.2.2.2.1 m
  have hangle : ContDiffOn ℝ m (numberProfileAngle b n) (Set.Ioi (-1)) :=
    (contDiffOn_const.mul (hnumber.comp_contDiffOn hratio)).div_const 2
  cases j with
  | zero => exact Real.contDiff_cos.comp_contDiffOn hangle
  | succ j => exact (Real.contDiff_sin.comp_contDiffOn hangle).mul contDiffOn_const

theorem measurable_numberRow (c : Constants) (b : Guard.Steps) (n j : ℕ) :
    Measurable (fun k : Shell n => Guard.numberRow c b k j) := by
  have ha := measurable_guardA c n
  have hr : Measurable fun k : Shell n => n / (1 + Guard.A c k)^6 :=
    measurable_const.div ((measurable_const.add ha).pow_const 6)
  have hn : Measurable b.number := (b.support.2.2.2.2.2.2.1 0).continuous.measurable
  have hangle : Measurable (Guard.angle c b : Shell n → ℝ) :=
    (measurable_const.mul (hn.comp hr)).div_const 2
  cases j with
  | zero => exact Real.continuous_cos.measurable.comp hangle
  | succ j => exact (Real.continuous_sin.measurable.comp hangle).mul measurable_const

theorem numberRow_vacuum (c : Constants) (b : Guard.Steps) (k : Shell 0) :
    Guard.numberRow c b k 0 = 1 ∧ ∀ j, Guard.numberRow c b k (j + 1) = 0 := by
  apply Canonical.BH.numberRow_low
  norm_num [Guard.A, sumEnergy]

theorem numberRow_succ_eq_zero (c : Constants) (b : Guard.Steps) {n : ℕ} (k : Shell n)
    (j : ℕ) (hn : (n : ℝ) ∉ Set.Icc (r (j + 1) / 2) (2 * r (j + 1))) :
    Guard.numberRow c b k (j + 1) = 0 := by
  have hz : b.counts j n = 0 := by
    by_contra h
    exact hn ((b.dyadic.1 j).2 (subset_tsupport _ (Function.mem_support.mpr h)))
  simp only [Guard.numberRow, hz, mul_zero]

theorem numberRow_abs_le_one (c : Constants) (b : Guard.Steps) {n : ℕ} (k : Shell n) (j : ℕ) :
    |Guard.numberRow c b k j| ≤ 1 := by
  have hb := le_hasSum (Canonical.BH.numberRow_square c b k) j (fun i _ => sq_nonneg _)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem guardSteps_numberRow_square (c : Constants) {n : ℕ} (k : Shell n) :
    HasSum (fun j => Guard.numberRow c guardSteps k j ^ 2) 1 :=
  Canonical.BH.numberRow_square c guardSteps k

end QG.Scalar.Fields
