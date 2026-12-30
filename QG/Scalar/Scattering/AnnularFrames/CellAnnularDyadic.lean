import QG.Canonical.CellFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Squared dyadic partition on the upper energy line. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology
namespace QG.Scalar.Scattering.AnnularFrame

private def angle (t : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (2 * (t - 5 / 4))

/-- A smooth real square-partition generator with support strictly inside
the required open dyadic shell. -/
def chi (t : ℝ) : ℝ := Real.sin (angle (2 * t)) * Real.cos (angle t)

private theorem angle_zero {t : ℝ} (h : t ≤ 5 / 4) : angle t = 0 := by
  rw [angle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem angle_full {t : ℝ} (h : 7 / 4 ≤ t) : angle t = Real.pi / 2 := by
  rw [angle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem angle_smooth (d : ℕ) : ContDiff ℝ d angle := by
  unfold angle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem chi_smooth (d : ℕ) : ContDiff ℝ d chi :=
  (((angle_smooth d).comp (by fun_prop)).sin).mul (angle_smooth d).cos

theorem chi_abs_le_one (t : ℝ) : |chi t| ≤ 1 := by
  rw [chi, abs_mul]
  simpa only [one_mul] using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    (abs_nonneg _) (zero_le_one' ℝ)

private theorem chi_low {t : ℝ} (ht : t ≤ 5 / 8) : chi t = 0 := by
  rw [chi, angle_zero (by linarith : 2 * t ≤ 5 / 4), Real.sin_zero, zero_mul]

private theorem chi_high {t : ℝ} (ht : 7 / 4 ≤ t) : chi t = 0 := by
  rw [chi, angle_full ht, Real.cos_pi_div_two, mul_zero]

theorem chi_support : tsupport chi ⊆ Set.Ioo (1 / 2 : ℝ) 2 := by
  have hS : Function.support chi ⊆ Set.Icc (5 / 8 : ℝ) (7 / 4) := by
    intro t ht
    rw [Function.mem_support] at ht
    exact ⟨le_of_not_gt fun h => ht (chi_low h.le), le_of_not_gt fun h => ht (chi_high h.le)⟩
  intro t ht
  have h := closure_minimal hS isClosed_Icc ht
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private def step (t : ℝ) : ℝ := Real.sin (angle t) ^ 2

private theorem step_zero {t : ℝ} (ht : t ≤ 5 / 4) : step t = 0 := by
  rw [step, angle_zero ht, Real.sin_zero]
  norm_num

private theorem step_one {t : ℝ} (ht : 7 / 4 ≤ t) : step t = 1 := by
  rw [step, angle_full ht, Real.sin_pi_div_two, one_pow]

private theorem step_le_one (t : ℝ) : step t ≤ 1 := Real.sin_sq_le_one _

private theorem chi_sq (t : ℝ) : chi t ^ 2 = step (2 * t) - step t := by
  by_cases h : t ≤ 5 / 4
  · rw [chi, angle_zero h, Real.cos_zero, mul_one, step_zero h, sub_zero]
    rfl
  · have h2 : 7 / 4 ≤ 2 * t := by linarith
    rw [chi, angle_full h2, Real.sin_pi_div_two, one_mul, step_one h2]
    unfold step
    linarith [Real.sin_sq_add_cos_sq (angle t)]

private def dyad (m : ℕ) (E : ℝ) (i : ℕ) : ℝ :=
  if m ≤ i then chi (E / (2 : ℝ)^i) else 0

theorem dyadic_hasSum (m : ℕ) (E : ℝ) :
    HasSum (fun i => dyad m E i ^ 2) (step (2 * E / (2 : ℝ)^m)) := by
  let g (i : ℕ) := step (2 * E / (2 : ℝ)^(max i m))
  have hd (i : ℕ) : dyad m E i ^ 2 = g i - g (i+1) := by
    by_cases hi : m ≤ i
    · simp only [dyad, ite_eq_left hi, chi_sq, g, max_eq_left hi, max_eq_left (hi.trans (Nat.le_succ i))]
      have harg : E / (2 : ℝ)^i = 2 * E / (2 : ℝ)^(i+1) := by
        rw [pow_succ]
        field_simp
      rw [← mul_div_assoc, harg]
    · have hil : i ≤ m := by omega
      have hir : i+1 ≤ m := by omega
      simp [dyad, hi, g, max_eq_right hil, max_eq_right hir]
  have hsum (N : ℕ) : (∑ i ∈ Finset.range N, dyad m E i ^ 2) = g 0 - g N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hd]
      ring
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (8 * E / 5) (show (1 : ℝ) < 2 by norm_num)
  have hlow (i : ℕ) (hi : j ≤ i) : g i = 0 := by
    have hpow : (2 : ℝ)^j ≤ 2^(max i m) := pow_le_pow_right₀ (by norm_num)
      (hi.trans (le_max_left i m))
    apply step_zero
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hg : g 0 = step (2 * E / (2 : ℝ)^m) := by simp [g]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _)]; rw [← hg]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop j] with i hi
  simp [hsum, hlow i hi]

theorem dyadic_squares_le_one (m : ℕ) (E : ℝ) :
    (∑' i : ℕ, (if m ≤ i then chi (E / (2 : ℝ)^i) else 0)^2) ≤ 1 :=
  (dyadic_hasSum m E).tsum_eq.trans_le (step_le_one _)

theorem dyadic_squares (m : ℕ) (E : ℝ) (hE : (2 : ℝ)^(m+1) ≤ E) :
    (∑' i : ℕ, (if m ≤ i then chi (E / (2 : ℝ)^i) else 0)^2) = 1 := by
  refine (dyadic_hasSum m E).tsum_eq.trans (step_one ?_)
  apply (le_div_iff₀ (by positivity)).2
  rw [pow_succ] at hE
  linarith [show 0 ≤ (2 : ℝ)^m by positivity]

end QG.Scalar.Scattering.AnnularFrame
