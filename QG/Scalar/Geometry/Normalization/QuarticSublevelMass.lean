import QG.Scalar.Geometry.Normalization.FourthDerivativeSublevels
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A uniform integral bound extracted from the quartic sublevel law. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry

/-- A fourth-power sublevel law controls the regularized inverse uniformly
over positive regularization scales. The estimate uses a dyadic partition
in the fourth-root scale. -/
theorem lintegral_regularized_inverse_le_of_quartic_sublevel
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ t : ℝ, 0 < t → μ {x | f x ≤ t^4} ≤ ENNReal.ofReal (C * t))
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (r^3 / (f x + r^4)) ∂μ ≤ ENNReal.ofReal (16 * C / 7) := by
  classical
  let a (n : ℕ) := (2 : ℝ)^n * r
  let E (n : ℕ) := {x | f x ≤ (a (n + 1))^4}
  let F (n : ℕ) (x : α) := (E n).indicator (fun _ => ENNReal.ofReal (r^3 / (a n)^4)) x
  have hapos (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le hm measurable_const
  have hA : Tendsto a atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hr
  have hExists (x : α) : ∃ n : ℕ, x ∈ E n := by
    obtain ⟨n, hn⟩ := ((tendsto_atTop.1 hA) (max 1 (f x))).exists
    have hn' : max 1 (f x) ≤ a n := hn
    have ha₁ : 1 ≤ a n := (le_max_left ..).trans hn'
    have ha₂ : a n ≤ a (n + 1) := by
      rw [show a (n + 1) = 2 * a n by simp only [a, pow_succ]; ring]
      linarith only [hapos n]
    have hpow : a (n + 1) ≤ (a (n + 1))^4 := le_self_pow₀ (ha₁.trans ha₂) (by decide)
    exact ⟨n, (le_max_right ..).trans (hn'.trans (ha₂.trans hpow))⟩
  have hDom (x : α) : ENNReal.ofReal (r^3 / (f x + r^4)) ≤ ∑' n, F n x := by
    let n := Nat.find (hExists x)
    have hmem : x ∈ E n := Nat.find_spec (hExists x)
    have hden : (a n)^4 ≤ f x + r^4 := by
      cases hn : n with
      | zero => simp only [a, pow_zero, one_mul]; linarith only [hf x]
      | succ m =>
        have hm' : m < Nat.find (hExists x) := by change m < n; omega
        have hprev := Nat.find_min (hExists x) hm'
        change ¬ f x ≤ (a (m+1))^4 at hprev
        linarith only [not_le.mp hprev, pow_pos hr 4]
    calc
      ENNReal.ofReal (r^3 / (f x + r^4)) ≤ F n x := by
        rw [show F n x = ENNReal.ofReal (r^3 / (a n)^4) from indicator_of_mem hmem _]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
          (by positivity) (pow_pos (hapos n) 4) hden)
      _ ≤ ∑' j, F j x := ENNReal.le_tsum (f := fun j => F j x) n
  have hIntegral (n : ℕ) : (∫⁻ x, F n x ∂μ) ≤ ENNReal.ofReal (2 * C * ((1 : ℝ) / 8)^n) := by
    rw [show (∫⁻ x, F n x ∂μ) =
        ENNReal.ofReal (r^3 / (a n)^4) * μ (E n) from lintegral_indicator_const (hE n) _]
    refine (mul_le_mul_of_nonneg_left (hs _ (hapos (n + 1))) bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold a
    rw [show (2 : ℝ)^(n+1) = 2^n * 2 from pow_succ _ _, mul_pow, ← pow_mul, div_pow]
    have hh : (2 : ℝ) ^ (n * 4) = (2 : ℝ)^n * (8 : ℝ)^n := by
      rw [pow_mul, ← pow_mul, Nat.mul_comm n 4, pow_mul, ← mul_pow]
      norm_num
    rw [hh]
    field_simp [hr.ne', pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0),
      pow_ne_zero n (by norm_num : (8 : ℝ) ≠ 0)]
    ring
  calc
    _ ≤ ∫⁻ x, ∑' n, F n x ∂μ := lintegral_mono hDom
    _ = ∑' n, ∫⁻ x, F n x ∂μ := lintegral_tsum fun n =>
      (measurable_const.indicator (hE n)).aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * C * ((1 : ℝ) / 8)^n) := ENNReal.tsum_le_tsum hIntegral
    _ = ENNReal.ofReal (16 * C / 7) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
          (by norm_num)).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The quartic sublevel law on an interval supplies a mass bound
uniform in the positive regularization scale. -/
theorem lintegral_regularized_inverse_le_of_fourthDeriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hn : ∀ t, 0 ≤ f t) {a b c : ℝ} (hc : 0 < c)
    (h4 : ∀ t ∈ Icc a b, c ≤ iteratedDeriv 4 f t) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (r^3 / (f x + r^4)) ≤
      ENNReal.ofReal (16 * (8 * max 1 (121 / c)) / 7) := by
  let K := max 1 (121 / c)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hKc : 121 ≤ K * c := (div_le_iff₀ hc).1 (le_max_right ..)
  have hPow : K ≤ K^4 := le_self_pow₀ (le_max_left ..) (by decide)
  have hstrict : 120 < c * K^4 := by
    have hmul := mul_le_mul_of_nonneg_left hPow hc.le
    linarith only [hKc, hmul, mul_comm c K]
  refine lintegral_regularized_inverse_le_of_quartic_sublevel hf.continuous.measurable hn
    (by positivity : 0 ≤ 8 * K) ?_ hr
  intro t ht
  have hmeas : MeasurableSet {x | f x ≤ t^4} :=
    measurableSet_le hf.continuous.measurable measurable_const
  rw [Measure.restrict_apply hmeas]
  have hset : {x | f x ≤ t^4} ∩ Icc a b = {x ∈ Icc a b | 0 ≤ f x ∧ f x ≤ t^4} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, hn x, true_and, and_comm]
  rw [hset]
  have hsmall : 120 * t^4 / (K * t)^4 < c := by
    rw [div_lt_iff₀ (pow_pos (mul_pos hK ht) 4), mul_pow]
    nlinarith only [mul_lt_mul_of_pos_right hstrict (pow_pos ht 4)]
  simpa only [mul_assoc] using volume_nonnegative_fourthDeriv_sublevel_le hf (mul_pos hK ht)
    (pow_nonneg ht.le 4) h4 hsmall

end QG.Scalar.Geometry
