import QG.Boson.Dyadic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A single-leg majorant for the white cubic cutoff multiplier. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Boson
open ScalarModel

/-- The radial majorant at the first retained scale. -/
def shellMajorant (n : ℕ) (x : Space3) : ℝ := if ‖x‖ ≤ 2 / (2 : ℝ) ^ n then 1 / ‖x‖ else 0

theorem shellMajorant_nonneg (n : ℕ) (x : Space3) : 0 ≤ shellMajorant n x := by
  unfold shellMajorant
  split_ifs <;> positivity

private theorem measurable_shellMajorant (n : ℕ) : Measurable (shellMajorant n) := by
  unfold shellMajorant
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) measurable_const

theorem shellMajorant_mem (n : ℕ) : MemLp (shellMajorant n) 2 volume := by
  apply (memLp_two_iff_integrable_sq (measurable_shellMajorant n).aestronglyMeasurable).mpr
  let g (x : Space3) := shellMajorant n x ^ 2
  have hg : AEStronglyMeasurable g volume := ((measurable_shellMajorant n).pow_const 2).aestronglyMeasurable
  have hball : IntegrableOn g (Metric.ball 0 3) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
      (by norm_num) (by norm_num) _ hg
    refine Eventually.of_forall fun x => ?_
    rw [show ‖g x‖ = g x from Real.norm_of_nonneg (sq_nonneg _), one_mul]
    unfold g shellMajorant
    split_ifs
    · rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, one_div, inv_pow]
    · rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hle : 2 / (2 : ℝ) ^ n ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  have hgi : (Metric.ball (0 : Space3) 3).indicator g = g := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Space3) 3
    · exact Set.indicator_of_mem hx g
    · have hn : ¬ ‖x‖ ≤ 2 / (2 : ℝ) ^ n := by
        intro hb
        exact hx (mem_ball_zero_iff.mpr ((hb.trans hle).trans_lt (by norm_num)))
      simp [Set.indicator_of_notMem hx, g, shellMajorant, hn]
  change Integrable g volume
  rw [← hgi]
  exact hball.integrable_indicator Metric.isOpen_ball.measurableSet

private theorem shellMajorant_dilate (n : ℕ) (x : Space3) :
    shellMajorant n x = (2 : ℝ) ^ n * shellMajorant 0 (((2 : ℝ) ^ n) • x) := by
  let r := (2 : ℝ) ^ n
  have hr : 0 < r := by positivity
  have hn : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hi : ‖x‖ ≤ 2 / r ↔ r * ‖x‖ ≤ 2 := by rw [le_div_iff₀ hr, mul_comm]
  change (if ‖x‖ ≤ 2 / r then 1 / ‖x‖ else 0) =
    r * (if ‖r • x‖ ≤ 2 / (2 : ℝ) ^ (0 : ℕ) then 1 / ‖r • x‖ else 0)
  simp only [pow_zero, div_one, hn, ← hi]
  split_ifs
  · rw [one_div, one_div, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one]
  · rw [mul_zero]

theorem shellMajorant_sq (n : ℕ) :
    (∫ x, shellMajorant n x ^ 2) = (∫ x, shellMajorant 0 x ^ 2) / (2 : ℝ) ^ n := by
  have hr : 0 < (2 : ℝ) ^ n := by positivity
  simp_rw [shellMajorant_dilate n, mul_pow, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => shellMajorant 0 x ^ 2) ((2 : ℝ) ^ n)
    (hR := hr.le), finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

private theorem cutoff_scale (cut : ShearCut) (k : Shell 3) (h : cut.weight k ≠ 0) :
    ∃ r : ℝ, (2 : ℝ) ^ cut.first ≤ r ∧
      (∀ j, r * ‖k j‖ ≤ 2) ∧
      (∀ j, 1 < r * Real.sqrt (Real.log (2 + r)) * ‖k j‖) := by
  let v := Real.sqrt (∑ i, ‖k i‖ ^ 2)
  let rj (j : ℕ) := (2 : ℝ) ^ (j + cut.first)
  let term (j : ℕ) := cut.rho (rj j * v) * ∏ i, cut.mu (rj j * Real.sqrt (Real.log (2 + rj j)) * ‖k i‖)
  have he : ∃ j, term j ≠ 0 := by
    by_contra! he
    exact h (show (∑' j, term j) = 0 by simp only [he, tsum_zero])
  obtain ⟨j, hj⟩ := he
  let r := rj j
  have hr : 0 ≤ r := by positivity
  have hρ : cut.rho (r * v) ≠ 0 := by
    intro hz
    exact hj (show cut.rho (r * v) * _ = 0 by rw [hz, zero_mul])
  have hs := cut.support (subset_tsupport cut.rho (Function.mem_support.mpr hρ))
  refine ⟨r, pow_le_pow_right₀ (by norm_num) (Nat.le_add_left cut.first j), fun i => ?_, fun i => ?_⟩
  · have hi : ‖k i‖ ≤ v :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
        (Finset.single_le_sum (f := fun j : Fin 3 => ‖k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (mul_le_mul_of_nonneg_left hi hr).trans hs.2.le
  · by_contra! hh
    have hz : (∏ a : Fin 3, cut.mu (r * Real.sqrt (Real.log (2 + r)) * ‖k a‖)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (cut.step.2.1 _ hh)
    exact hj (show cut.rho (r * v) * _ = 0 by rw [hz, mul_zero])

private theorem sqrt_log_cube_le {r : ℝ} (hr : 1 ≤ r) :
    Real.sqrt (Real.log (2 + r)) ^ 3 ≤ 9 * r := by
  let t := 2 + r
  have ht : 0 < t := by dsimp [t]; linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by dsimp [t]; linarith)
  let u := t ^ (1 / 3 : ℝ)
  have hu : u ^ (3 : ℕ) = t := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hbound : Real.log t ≤ 3 * u := by
    calc
      Real.log t ≤ u / (1 / 3 : ℝ) := Real.log_le_rpow_div ht.le (by norm_num)
      _ = 3 * u := by ring
  have hcube : Real.log t ^ (3 : ℕ) ≤ 27 * t := by
    calc
      Real.log t ^ (3 : ℕ) ≤ (3 * u) ^ (3 : ℕ) := pow_le_pow_left₀ hlog hbound 3
      _ = 27 * t := by rw [mul_pow, hu]; norm_num
  have hsq : (Real.sqrt (Real.log t) ^ (3 : ℕ)) ^ (2 : ℕ) = Real.log t ^ (3 : ℕ) := by
    rw [← pow_mul, mul_comm (3 : ℕ), pow_mul, Real.sq_sqrt hlog]
  have hnonneg : 0 ≤ r := zero_le_one.trans hr
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity : 0 ≤ 9 * r) (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [hsq]
  refine hcube.trans ?_
  dsimp [t]
  nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hr)]

private theorem ratio_le (r : ℝ) (d : Fin 3 → ℝ) (hr : 1 ≤ r) (hd : ∀ j, 0 < d j)
    (hupper : ∀ j, r * d j ≤ 2) (hlower : ∀ j, 1 ≤ r * Real.sqrt (Real.log (2 + r)) * d j)
    (i : Fin 3) : (∑ j, d j) / Real.sqrt (∏ j, d j) ≤ 36 / d i := by
  let s := ∑ j, d j
  let p := ∏ j, d j
  let l := Real.sqrt (Real.log (2 + r))
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => (hd j).le
  have hp : 0 < p := Finset.prod_pos fun j _ => hd j
  have hsum : r * s ≤ 6 := by
    change r * (∑ j, d j) ≤ 6
    rw [Finset.mul_sum]
    calc
      (∑ j, r * d j) ≤ ∑ _j : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun j _ => hupper j
      _ = 6 := by norm_num
  have hprod : 1 ≤ (r * l) ^ (3 : ℕ) * p := by
    calc
      1 ≤ ∏ j, r * l * d j := Finset.one_le_prod₀ fun j _ => hlower j
      _ = (r * l) ^ (3 : ℕ) * p := by simp [p, Finset.prod_mul_distrib]
  have hscaled : r * s ≤ 18 * r ^ 2 * Real.sqrt p := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg hrpos.le hs) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp
    calc
      (r * s) ^ 2 ≤ (6 : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg hrpos.le hs) hsum 2
      _ ≤ 36 * ((r * l) ^ (3 : ℕ) * p) := by linarith
      _ = 36 * r ^ 3 * p * l ^ 3 := by ring
      _ ≤ 36 * r ^ 3 * p * (9 * r) := mul_le_mul_of_nonneg_left (sqrt_log_cube_le hr) (by positivity)
      _ = (18 * r ^ 2 * Real.sqrt p) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp.le]
        ring
  have hnum : s ≤ (18 * r) * Real.sqrt p := by
    apply (mul_le_mul_iff_right₀ hrpos).mp
    calc
      r * s ≤ 18 * r ^ 2 * Real.sqrt p := hscaled
      _ = r * ((18 * r) * Real.sqrt p) := by ring
  have hri : r ≤ 2 / d i := (le_div_iff₀ (hd i)).mpr (hupper i)
  calc
    s / Real.sqrt p ≤ 18 * r := (div_le_iff₀ (Real.sqrt_pos_of_pos hp)).mpr hnum
    _ ≤ 18 * (2 / d i) := mul_le_mul_of_nonneg_left hri (by norm_num)
    _ = 36 / d i := by ring

theorem dyadic_bound : ∃ C : ℝ, 0 < C ∧ ∀ (cut : ShearCut) (k : Shell 3) (i : Fin 3),
    cut.weight k * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) ≤ C * shellMajorant cut.first (k i) := by
  refine ⟨36, by norm_num, fun cut k i => ?_⟩
  by_cases hw : cut.weight k = 0
  · rw [hw, zero_mul, zero_div]
    exact mul_nonneg (by norm_num) (shellMajorant_nonneg cut.first (k i))
  · obtain ⟨r, hfirst, hu, hl⟩ := cutoff_scale cut k hw
    have hr : 1 ≤ r := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hfirst
    have hd (j : Fin 3) : 0 < ‖k j‖ := norm_pos_iff.mpr ((weight_small cut k hw).2 j)
    have hmem : ‖k i‖ ≤ 2 / (2 : ℝ) ^ cut.first := by
      rw [le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ cut.first)]
      exact (mul_le_mul_of_nonneg_left hfirst (norm_nonneg _)).trans (by simpa only [mul_comm] using hu i)
    rw [shellMajorant, ite_eq_left hmem, mul_div_assoc]
    refine (mul_le_of_le_one_left (div_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (k j))
      (Real.sqrt_nonneg _)) (weight_bounds cut k).2).trans ?_
    simpa only [mul_one_div] using ratio_le r (fun j => ‖k j‖) hr hd hu (fun j => (hl j).le) i

end QG.Boson
