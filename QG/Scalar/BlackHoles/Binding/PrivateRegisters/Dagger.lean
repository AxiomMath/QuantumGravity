import QG.ScalarModel.BlackHoles.Storage
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Uniform enclosure for the access radius of Volume V, equations `sp:V:bdagger` and
`sp:V:over`. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Binding

/-- The radicand in the access-radius integrand, parameterized by `r = b / 4`. -/
def daggerRadial (r t : ℝ) : ℝ := 1 - t + r ^ 2 * t ^ 4

/-- The continuous extension of the access-radius integrand to `t = 0`. -/
def daggerIntegrand (r t : ℝ) : ℝ :=
  (1 - r ^ 2 * t ^ 3) / (Real.sqrt (daggerRadial r t) * (1 + Real.sqrt (daggerRadial r t)))

private def slope (r : ℝ) : ℝ := 1 - r ^ 2

private def reference (r t : ℝ) : ℝ := Real.sqrt (1 - slope r * t)

private def correction (r t : ℝ) : ℝ := r ^ 2 * (1 - t ^ 3) / (reference r t) ^ 2

private def base (r t : ℝ) : ℝ := slope r / (reference r t * (1 + reference r t))

private def first (r t : ℝ) : ℝ := correction r t / reference r t

private def second (r t : ℝ) : ℝ := t * correction r t ^ 2 / reference r t

private def model (r p k t : ℝ) : ℝ := base r t + p * first r t + k * second r t

private def lowerFirst : ℝ := 1 / 2 - (5 / 16) * 0.0245 ^ 2

private def lowerSecond : ℝ := 3 / 8 + (5 / 8) * 0.0245

theorem daggerRadial_pos {r t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < daggerRadial r t := by
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · unfold daggerRadial
    positivity
  · simpa [daggerRadial] using sq_pos_of_pos hr

theorem daggerIntegrand_continuousOn {r : ℝ} (hr : 0 < r) :
    ContinuousOn (daggerIntegrand r) (Set.Icc 0 1) := by
  unfold daggerIntegrand
  apply (by fun_prop : ContinuousOn (fun t : ℝ => 1 - r ^ 2 * t ^ 3) _).div
    (by unfold daggerRadial; fun_prop)
  intro t ht
  have hs := Real.sqrt_pos.mpr (daggerRadial_pos hr ht)
  positivity

theorem daggerIntegrand_intervalIntegrable {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (daggerIntegrand r) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le zero_le_one] using daggerIntegrand_continuousOn hr

theorem daggerIntegrand_eq {r t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hn : t ≠ 0) :
    daggerIntegrand r t = ((Real.sqrt (daggerRadial r t))⁻¹ - 1) / t := by
  have hp := daggerRadial_pos hr ht
  have hs := Real.sqrt_pos.mpr hp
  have hsum : 1 + Real.sqrt (daggerRadial r t) ≠ 0 := by positivity
  have hsq : Real.sqrt (daggerRadial r t) ^ 2 = 1 - t + r ^ 2 * t ^ 4 :=
    Real.sq_sqrt hp.le
  unfold daggerIntegrand
  field_simp [hs.ne', hsum, hn]
  linear_combination hsq

private lemma integral_regular {b : ℝ} (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, ((Real.sqrt (1 - t + b ^ 2 * t ^ 4 / 16))⁻¹ - 1) / t) =
      ∫ t in (0 : ℝ)..1, daggerIntegrand (b / 4) t := by
  apply intervalIntegral.integral_congr_ae
  -- The interval integral on 0..1 uses Ioc 0 1, where t ≠ 0.
  filter_upwards [] with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have harg : 1 - t + b ^ 2 * t ^ 4 / 16 = daggerRadial (b / 4) t := by
    unfold daggerRadial
    ring
  rw [harg]
  exact (daggerIntegrand_eq (by positivity) ⟨ht.1.le, ht.2⟩ ht.1.ne').symm

private lemma reference_arg_pos {r t : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - slope r * t := by
  have ha : 0 < slope r := by unfold slope; nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have h : slope r * t ≤ slope r * 1 := mul_le_mul_of_nonneg_left ht.2 ha.le
  unfold slope at *
  nlinarith [sq_pos_of_pos hr]

private lemma reference_pos {r t : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < reference r t :=
  Real.sqrt_pos.mpr (reference_arg_pos hr hr1 ht)

private lemma reference_sq {r t : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : reference r t ^ 2 = 1 - slope r * t :=
  Real.sq_sqrt (reference_arg_pos hr hr1 ht).le

private lemma continuous_reference (r : ℝ) : Continuous (reference r) := by
  unfold reference slope
  fun_prop

private lemma continuous_base {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ContinuousOn (base r) (Set.Icc 0 1) := by
  unfold base
  have hc := (continuous_reference r).continuousOn (s := Set.Icc (0 : ℝ) 1)
  exact continuousOn_const.div (hc.mul (continuousOn_const.add hc)) fun t ht => by
    have := reference_pos hr hr1 ht
    positivity

private lemma continuous_correction {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ContinuousOn (correction r) (Set.Icc 0 1) := by
  unfold correction
  apply (by fun_prop : ContinuousOn (fun t : ℝ => r ^ 2 * (1 - t ^ 3)) _).div
    ((continuous_reference r).continuousOn.pow 2)
  exact fun t ht => pow_ne_zero 2 (reference_pos hr hr1 ht).ne'

private lemma continuous_first {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ContinuousOn (first r) (Set.Icc 0 1) := by
  unfold first
  exact (continuous_correction hr hr1).div (continuous_reference r).continuousOn
    (fun t ht => (reference_pos hr hr1 ht).ne')

private lemma continuous_second {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ContinuousOn (second r) (Set.Icc 0 1) := by
  unfold second
  exact (continuousOn_id.mul ((continuous_correction hr hr1).pow 2)).div
    (continuous_reference r).continuousOn (fun t ht => (reference_pos hr hr1 ht).ne')

private lemma model_mem {r t p k : ℝ} (hr : 0 < r) (hr1 : r < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht0 : t ≠ 0) :
    model r p k t = ((1 + p * (t * correction r t) + k * (t * correction r t) ^ 2) /
      reference r t - 1) / t := by
  unfold model base first second
  have hs := reference_pos hr hr1 ht
  have hs1 : 1 + reference r t ≠ 0 := by positivity
  field_simp [ht0, hs.ne', hs1]
  linear_combination (reference_sq hr hr1 ht)

private lemma w_bounds {r t : ℝ} (hr : 0 < r) (hr1 : r ≤ 0.135)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ t * correction r t ∧ t * correction r t ≤ 1 / 16 := by
  have hrlt : r < 1 := by linarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hfac : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hprod : 0 ≤ 1 - t ^ 3 := by
    have := mul_nonneg hfac (show 0 ≤ 1 + t + t ^ 2 by nlinarith [ht.1, sq_nonneg t])
    nlinarith
  have hr2 : r ^ 2 ≤ 0.135 ^ 2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hnormal : (1 - t ^ 3) ≤ 3 * (1 - t) := by
    nlinarith [mul_nonneg hfac (show 0 ≤ 2 - t - t ^ 2 by linarith [ht.2])]
  have hbound : r ^ 2 * (1 - t ^ 3) ≤ (1 / 16) * (reference r t) ^ 2 := by
    rw [reference_sq hr hrlt ht]
    have h₁ := mul_le_mul_of_nonneg_left hnormal (sq_nonneg r)
    have h₂ := mul_le_mul_of_nonneg_right hr2 hfac
    have h₃ := mul_nonneg (sq_nonneg r) ht.1
    unfold slope
    linarith
  have hcor : 0 ≤ correction r t := by unfold correction; positivity
  constructor
  · exact mul_nonneg ht.1 hcor
  · calc
      t * correction r t ≤ 1 * correction r t := mul_le_mul_of_nonneg_right ht.2 hcor
      _ ≤ 1 / 16 := by
        rw [one_mul, correction]
        exact (div_le_iff₀ (sq_pos_of_pos (reference_pos hr hrlt ht))).2 hbound

-- In the cubic lower Taylor polynomial, bound w^3 below by
-- w*(2*0.0245*w - 0.0245^2) so the correction is quadratic.
private lemma inverseSqrt_bounds {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1 / 16) :
    1 + lowerFirst * w + lowerSecond * w ^ 2 ≤ (Real.sqrt (1 - w))⁻¹ ∧
      (Real.sqrt (1 - w))⁻¹ ≤ 1 + (1 / 2) * w + (2 / 5) * w ^ 2 := by
  have hroot : 0 < Real.sqrt (1 - w) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (Real.sqrt (1 - w)) ^ 2 = 1 - w := Real.sq_sqrt (by linarith)
  have hl : (1 - w) * (1 + w / 2 + (3 / 8) * w ^ 2 + (5 / 16) * w ^ 3) ^ 2 ≤ 1 := by
    nlinarith [pow_nonneg hw 4, pow_nonneg hw 5, pow_nonneg hw 6, pow_nonneg hw 7]
  have hw2 : w ^ 2 ≤ (1 / 16) ^ 2 := by
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hw1)]
  have hw3 : w ^ 3 ≤ (1 / 16) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hw2 hw]
  have hp : 0 ≤ 1 / 20 - 13 / 20 * w - 6 / 25 * w ^ 2 - 4 / 25 * w ^ 3 := by
    linarith
  have hu : 1 ≤ (1 - w) * (1 + (1 / 2) * w + (2 / 5) * w ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg w) hp]
  constructor
  · apply le_trans ?_ (show 1 + w / 2 + (3 / 8) * w ^ 2 + (5 / 16) * w ^ 3 ≤ _ from ?_)
    · unfold lowerFirst lowerSecond
      nlinarith [mul_nonneg hw (sq_nonneg (w - 0.0245))]
    rw [← one_div]
    apply (le_div_iff₀ hroot).2
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, hsq, one_pow, mul_comm]
    exact hl
  · rw [← one_div]
    apply (div_le_iff₀ hroot).2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsq, one_pow, mul_comm]
    exact hu

private lemma regular_between {r t : ℝ} (hr : 0 < r) (hr1 : r ≤ 0.135)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    model r lowerFirst lowerSecond t ≤ daggerIntegrand r t ∧
      daggerIntegrand r t ≤ model r (1 / 2) (2 / 5) t := by
  have hrlt : r < 1 := by linarith
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · norm_num [model, base, first, second, daggerIntegrand, daggerRadial, correction, reference, slope, lowerFirst]
    constructor <;> nlinarith [sq_nonneg r]
  have hs := reference_pos hr hrlt ht
  let w := t * correction r t
  obtain ⟨hw, hw1⟩ := w_bounds hr hr1 ht
  change 0 ≤ w at hw
  change w ≤ 1 / 16 at hw1
  have hradial : daggerRadial r t = (reference r t) ^ 2 * (1 - w) := by
    dsimp only [w, correction]
    field_simp [hs.ne']
    rw [reference_sq hr hrlt ht]
    unfold daggerRadial slope
    ring
  have hsqrt : Real.sqrt (daggerRadial r t) = reference r t * Real.sqrt (1 - w) := by
    rw [hradial, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  obtain ⟨hl, hu⟩ := inverseSqrt_bounds hw hw1
  rw [model_mem hr hrlt ht ht0.ne', model_mem hr hrlt ht ht0.ne', daggerIntegrand_eq hr ht ht0.ne', hsqrt, mul_inv,
    mul_comm ((reference r t)⁻¹), ← div_eq_mul_inv]
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hl hs.le) 1) ht0.le,
    div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right hu hs.le) 1) ht0.le⟩

/-- Volume V's continuous integrand agrees with the certified radius integral. -/
theorem dagger_eq_regular {b : ℝ} (hb : 0 < b) :
    QG.ScalarModel.BH.dagger b = 2 * Real.exp (-(∫ t in (0 : ℝ)..1, daggerIntegrand (b / 4) t)) := by
  rw [QG.ScalarModel.BH.dagger, integral_regular hb]

private lemma reference_deriv {r t : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (reference r) (-slope r / (2 * reference r t)) t := by
  have h : HasDerivAt (fun u => 1 - slope r * u) (-slope r) t :=
    by simpa only [id_eq, mul_one] using! ((hasDerivAt_id t).const_mul (slope r)).const_sub 1
  convert (Real.hasDerivAt_sqrt (reference_arg_pos hr hr1 ht).ne').comp t h using 1
  · rfl
  · rw [div_mul_eq_mul_div, one_mul]
    rfl

private lemma reference_zero (r : ℝ) : reference r 0 = 1 := by
  norm_num [reference]

private lemma reference_one {r : ℝ} (hr : 0 < r) : reference r 1 = r := by
  unfold reference slope
  rw [mul_one, sub_sub_cancel, Real.sqrt_sq hr.le]

private lemma integrable_of_cont {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc 0 1)) :
    IntervalIntegrable f volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le zero_le_one] using h

private lemma ibase {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ t in (0 : ℝ)..1, base r t) = 2 * Real.log 2 - 2 * Real.log (1 + r) := by
  have hint := integrable_of_cont (continuous_base hr hr1)
  let F t := (-2) * Real.log (1 + reference r t)
  calc
    _ = F 1 - F 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      have hs := reference_pos hr hr1 ht
      have hsum : 1 + reference r t ≠ 0 := by positivity
      have h := (((reference_deriv hr hr1 ht).const_add 1).log hsum).const_mul (-2)
      change HasDerivAt F _ _ at h
      convert h using 1
      unfold base
      field_simp [hs.ne', hsum]
    _ = _ := by dsimp only [F]; rw [reference_one hr, reference_zero]; ring_nf

-- Put s = reference r t and c = slope(r)^3 - 1. Then the two correction
-- integrands, in s, are multiples of P(s)/s^2 and (1-s^2)*P(s)^2/s^4.
private def P (c s : ℝ) : ℝ := c + 3 * s ^ 2 - 3 * s ^ 4 + s ^ 6

private def primitiveFirst (c s : ℝ) : ℝ :=
  -c * s⁻¹ + 3 * s - s ^ 3 + s ^ 5 / 5

private def primitiveSecond (c s : ℝ) : ℝ :=
  (-c ^ 2 / 3) * (s ^ 3)⁻¹ - (6 * c - c ^ 2) * s⁻¹ + (9 - 12 * c) * s +
  (8 * c - 27) * s ^ 3 / 3 + (33 - 2 * c) * s ^ 5 / 5 -
  3 * s ^ 7 + (7 / 9) * s ^ 9 - s ^ 11 / 11

private lemma primitiveFirst_deriv {c s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (primitiveFirst c) (P c s / s ^ 2) s := by
  let h := hasDerivAt_id s
  unfold primitiveFirst
  convert (((h.inv hs).const_mul (-c)).add (h.const_mul 3)).sub (h.pow 3)
    |>.add ((h.pow 5).div_const 5) using 1
  · rfl
  · simp only [P, id_eq]
    field_simp [hs]
    ring

private lemma primitiveSecond_deriv {c s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (primitiveSecond c) ((1 - s ^ 2) * P c s ^ 2 / s ^ 4) s := by
  let h := hasDerivAt_id s
  have h₁ := (((h.pow 3).inv (pow_ne_zero 3 hs)).const_mul (-c ^ 2 / 3)).sub
    ((h.inv hs).const_mul (6 * c - c ^ 2))
  have h₂ := (h₁.add (h.const_mul (9 - 12 * c))).add
    (((h.pow 3).const_mul (8 * c - 27)).div_const 3)
  have h₃ := (h₂.add (((h.pow 5).const_mul (33 - 2 * c)).div_const 5)).sub
    ((h.pow 7).const_mul 3)
  unfold primitiveSecond
  convert (h₃.add ((h.pow 9).const_mul (7 / 9))).sub ((h.pow 11).div_const 11) using 1
  · rfl
  · simp only [P, id_eq, Pi.pow_apply]
    field_simp [hs]
    ring

private def jFirst (r : ℝ) : ℝ :=
  let a := slope r
  (-2 * r ^ 2 / a ^ 4) * (primitiveFirst (a ^ 3 - 1) r - primitiveFirst (a ^ 3 - 1) 1)

private def jSecond (r : ℝ) : ℝ :=
  let a := slope r
  (-2 * r ^ 4 / a ^ 8) * (primitiveSecond (a ^ 3 - 1) r - primitiveSecond (a ^ 3 - 1) 1)

private lemma slope_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 < slope r := by
  unfold slope
  nlinarith [mul_pos hr (sub_pos.mpr hr1)]

private lemma P_reference {r t : ℝ} (hr : 0 < r) (hr1 : r < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    P ((slope r) ^ 3 - 1) (reference r t) = (slope r) ^ 3 * (1 - t ^ 3) := by
  unfold P
  rw [show reference r t ^ 4 = (reference r t ^ 2) ^ 2 by ring,
      show reference r t ^ 6 = (reference r t ^ 2) ^ 3 by ring, reference_sq hr hr1 ht]
  ring

private lemma ifirst {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ t in (0 : ℝ)..1, first r t) = jFirst r := by
  have hint := integrable_of_cont (continuous_first hr hr1)
  let a := slope r
  let F t := (-2 * r ^ 2 / a ^ 4) * primitiveFirst (a ^ 3 - 1) (reference r t)
  calc
    _ = F 1 - F 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      have hs := (reference_pos hr hr1 ht).ne'
      have ha := (slope_pos hr hr1).ne'
      have h := ((primitiveFirst_deriv (c := a ^ 3 - 1) hs).comp t
        (reference_deriv hr hr1 ht)).const_mul (-2 * r ^ 2 / a ^ 4)
      change HasDerivAt F _ _ at h
      convert h using 1
      dsimp only [a]
      rw [P_reference hr hr1 ht]
      unfold first correction
      field_simp [hs, ha]
    _ = _ := by simp only [F, reference_one hr, reference_zero, jFirst, a, mul_sub]

private lemma isecond {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ t in (0 : ℝ)..1, second r t) = jSecond r := by
  have hint := integrable_of_cont (continuous_second hr hr1)
  let a := slope r
  let F t := (-2 * r ^ 4 / a ^ 8) * primitiveSecond (a ^ 3 - 1) (reference r t)
  calc
    _ = F 1 - F 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      have hs := (reference_pos hr hr1 ht).ne'
      have ha := (slope_pos hr hr1).ne'
      have h := ((primitiveSecond_deriv (c := a ^ 3 - 1) hs).comp t
        (reference_deriv hr hr1 ht)).const_mul (-2 * r ^ 4 / a ^ 8)
      change HasDerivAt F _ _ at h
      convert h using 1
      dsimp only [a]
      rw [P_reference hr hr1 ht, reference_sq hr hr1 ht]
      unfold second correction
      field_simp [hs, ha]
      ring
    _ = _ := by simp only [F, reference_one hr, reference_zero, jSecond, a, mul_sub]

private lemma model_integrable {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (p k : ℝ) :
    IntervalIntegrable (model r p k) volume 0 1 := by
  unfold model
  exact ((integrable_of_cont (continuous_base hr hr1)).add
      ((integrable_of_cont (continuous_first hr hr1)).const_mul p)).add
    ((integrable_of_cont (continuous_second hr hr1)).const_mul k)

private def delta (r p k : ℝ) : ℝ := p * jFirst r + k * jSecond r

private lemma imodel {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (p k : ℝ) :
    (∫ t in (0 : ℝ)..1, model r p k t) =
      (2 * Real.log 2 - 2 * Real.log (1 + r)) + delta r p k := by
  have h0 := integrable_of_cont (continuous_base hr hr1)
  have h1 := (integrable_of_cont (continuous_first hr hr1)).const_mul p
  have h2 := (integrable_of_cont (continuous_second hr hr1)).const_mul k
  unfold model delta
  rw [intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ibase hr hr1, ifirst hr hr1, isecond hr hr1, add_assoc]

private lemma exp_model {r : ℝ} (hr : 0 < r) (d : ℝ) :
    2 * Real.exp (-((2 * Real.log 2 - 2 * Real.log (1 + r)) + d)) =
      (1 + r) ^ 2 / (2 * Real.exp d) := by
  rw [show -((2 * Real.log 2 - 2 * Real.log (1 + r)) + d) =
    ((Real.log (1 + r) + Real.log (1 + r)) - (Real.log 2 + Real.log 2)) - d by ring,
    Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_add,
    Real.exp_log (by positivity : 0 < 1 + r), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma dagger_enclosure {b : ℝ} (hb : 0 < b) (hb1 : b / 4 ≤ 0.135) :
    (1 + b / 4) ^ 2 / (2 * Real.exp (delta (b / 4) (1 / 2) (2 / 5))) ≤ QG.ScalarModel.BH.dagger b ∧
      QG.ScalarModel.BH.dagger b ≤
        (1 + b / 4) ^ 2 / (2 * Real.exp (delta (b / 4) lowerFirst lowerSecond)) := by
  let r := b / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have ireg := daggerIntegrand_intervalIntegrable hr
  have hlo := intervalIntegral.integral_mono_on zero_le_one
    (model_integrable hr hr1 lowerFirst lowerSecond) ireg
    (fun t ht => (regular_between hr hb1 ht).1)
  have hhi := intervalIntegral.integral_mono_on zero_le_one ireg
    (model_integrable hr hr1 (1 / 2) (2 / 5))
    (fun t ht => (regular_between hr hb1 ht).2)
  rw [imodel hr hr1] at hlo hhi
  rw [dagger_eq_regular hb, ← exp_model hr, ← exp_model hr]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hhi)) zero_le_two,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlo)) zero_le_two⟩

private lemma regular_antitone {r₁ r₂ t : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    daggerIntegrand r₂ t ≤ daggerIntegrand r₁ t := by
  have hr₂ := h₁.trans_le h₁₂
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 :=
    (pow_le_pow_left₀ h₁.le h₁₂ 2)
  have harg : daggerRadial r₁ t ≤ daggerRadial r₂ t := by
    unfold daggerRadial
    linarith [mul_le_mul_of_nonneg_right hsq (pow_nonneg ht.1 4)]
  have hs := Real.sqrt_le_sqrt harg
  have hs₁ := Real.sqrt_pos.mpr (daggerRadial_pos h₁ ht)
  have hs₂ := Real.sqrt_pos.mpr (daggerRadial_pos hr₂ ht)
  have hn : 1 - r₂ ^ 2 * t ^ 3 ≤ 1 - r₁ ^ 2 * t ^ 3 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hsq (pow_nonneg ht.1 3)) 1
  have hn₁ : 0 ≤ 1 - r₁ ^ 2 * t ^ 3 := by
    apply sub_nonneg.mpr
    calc
      _ ≤ (1 : ℝ) ^ 2 * (1 : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ h₁.le (h₁₂.trans h₂.le) 2)
          (pow_le_pow_left₀ ht.1 ht.2 3) (pow_nonneg ht.1 3) (by norm_num)
      _ = _ := by norm_num
  unfold daggerIntegrand
  exact (div_le_div_of_nonneg_right hn (by positivity)).trans
    (div_le_div_of_nonneg_left hn₁ (by positivity)
      (mul_le_mul hs (add_le_add_right hs 1) (by positivity) hs₂.le))

private lemma dagger_monotone {b₁ b₂ : ℝ} (h₁ : 0 < b₁) (h₁₂ : b₁ ≤ b₂) (h₂ : b₂ / 4 < 1) :
    QG.ScalarModel.BH.dagger b₁ ≤ QG.ScalarModel.BH.dagger b₂ := by
  have hb₂ := h₁.trans_le h₁₂
  rw [dagger_eq_regular h₁, dagger_eq_regular hb₂]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
  exact intervalIntegral.integral_mono_on zero_le_one
    (daggerIntegrand_intervalIntegrable (by positivity : 0 < b₂ / 4))
    (daggerIntegrand_intervalIntegrable (by positivity : 0 < b₁ / 4))
    (fun t ht => regular_antitone (by positivity) (by linarith) h₂ ht)

-- All endpoint arithmetic below is rational. The only exponential estimate uses
-- the fourth-order library remainder bound with the cubic Taylor polynomial.
private lemma exp_upper : Real.exp 0.02876 < 1.029178 := by
  have h := Real.exp_bound' (x := 0.02876) (by norm_num) (by norm_num) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_lower : (1.029136 : ℝ) < Real.exp 0.02872 := by
  have h := Real.exp_bound (x := 0.02872) (by norm_num) (n := 4) (by decide)
  have h' := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith

local notation "b₋" => (0.5364 : ℝ)
local notation "b₊" => (0.5366 : ℝ)

private lemma delta_left_upper : delta (b₋ / 4) (1 / 2) (2 / 5) ≤ 0.02876 := by
  norm_num [delta, jFirst, jSecond, slope, primitiveFirst, primitiveSecond]

private lemma delta_left_lower : (0.02872 : ℝ) ≤ delta (b₋ / 4) lowerFirst lowerSecond := by
  norm_num [delta, jFirst, jSecond, slope, primitiveFirst, primitiveSecond, lowerFirst, lowerSecond]

private lemma delta_right_lower : (0.02872 : ℝ) ≤ delta (b₊ / 4) lowerFirst lowerSecond := by
  norm_num [delta, jFirst, jSecond, slope, primitiveFirst, primitiveSecond, lowerFirst, lowerSecond]

/-- A tighter fixed left-endpoint enclosure used for the physical shell. -/
theorem dagger_left_bounds : QG.ScalarModel.BH.dagger b₋ ∈ Set.Ioo (0.6248 : ℝ) 0.624887 := by
  obtain ⟨hl, hu⟩ := dagger_enclosure (b := b₋) (by norm_num) (by norm_num)
  have hExpUpper := (Real.exp_le_exp.mpr delta_left_upper).trans_lt exp_upper
  have hExpLower := exp_lower.trans_le (Real.exp_le_exp.mpr delta_left_lower)
  constructor
  · apply lt_of_lt_of_le ?_ hl
    apply (lt_div_iff₀ (by positivity)).2
    calc
      _ ≤ (0.6248 : ℝ) * (2 * 1.029178) := by linarith
      _ < _ := by norm_num
  · apply lt_of_le_of_lt hu
    apply (div_lt_iff₀ (by positivity)).2
    calc
      _ < (0.624887 : ℝ) * (2 * 1.029136) := by norm_num
      _ ≤ _ := by linarith

/-- The access-radius enclosure holds on the full parameter interval used by `BH.Radius`. -/
theorem dagger_bounds {b : ℝ} (hb : b ∈ Set.Icc (0.5364 : ℝ) 0.5366) :
    QG.ScalarModel.BH.dagger b ∈ Set.Ioo (0.6247 : ℝ) 0.6251 := by
  have hleft := dagger_monotone (by norm_num : 0 < b₋) hb.1 (by linarith [hb.2])
  have hright := dagger_monotone (lt_of_lt_of_le (by norm_num) hb.1) hb.2
    (by norm_num : b₊ / 4 < 1)
  constructor
  · exact ((by norm_num : (0.6247 : ℝ) < 0.6248).trans dagger_left_bounds.1).trans_le hleft
  · apply lt_of_le_of_lt hright
    have hu := (dagger_enclosure (b := b₊) (by norm_num) (by norm_num)).2
    have hExpLower := exp_lower.trans_le (Real.exp_le_exp.mpr delta_right_lower)
    apply lt_of_le_of_lt hu
    apply (div_lt_iff₀ (by positivity)).2
    calc
      _ < (0.6251 : ℝ) * (2 * 1.029136) := by norm_num
      _ ≤ _ := by linarith

end QG.Scalar.Binding
