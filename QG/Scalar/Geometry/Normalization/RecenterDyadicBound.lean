import QG.Boson.WhiteSymbol
import QG.Boson.LabelBounds

/-! A sharper single-leg bound on the actual white cubic symbol. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Geometry

open ScalarModel Boson

private theorem survivingScale (cut : ShearCut) (k : Shell 3) (h : cut.weight k ≠ 0) :
    ∃ r : ℝ, (2 : ℝ) ^ cut.first ≤ r ∧
      (∀ j, r * ‖k j‖ ≤ 2) ∧
      (∀ j, 1 < r * Real.sqrt (Real.log (2 + r)) * ‖k j‖) := by
  let v := Real.sqrt (∑ i, ‖k i‖ ^ 2)
  let r (j : ℕ) := (2 : ℝ) ^ (j + cut.first)
  let term (j : ℕ) := cut.rho (r j * v) * ∏ i, cut.mu (r j * Real.sqrt (Real.log (2 + r j)) * ‖k i‖)
  obtain ⟨j, hj⟩ : ∃ j, term j ≠ 0 := by
    by_contra! he
    exact h (show (∑' j, term j) = 0 by simp only [he, tsum_zero])
  have hr : 0 ≤ r j := by positivity
  have hρ : cut.rho (r j * v) ≠ 0 := fun hz =>
    hj (show cut.rho (r j * v) * _ = 0 by rw [hz, zero_mul])
  have hs := cut.support (subset_tsupport cut.rho (Function.mem_support.mpr hρ))
  refine ⟨r j, pow_le_pow_right₀ (by norm_num) (Nat.le_add_left cut.first j), fun i => ?_, fun i => ?_⟩
  · have hi : ‖k i‖ ≤ v :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
        (Finset.single_le_sum (f := fun j : Fin 3 => ‖k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (mul_le_mul_of_nonneg_left hi hr).trans hs.2.le
  · by_contra! hh
    have hz : (∏ a : Fin 3, cut.mu (r j * Real.sqrt (Real.log (2 + r j)) * ‖k a‖)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (cut.step.2.1 _ hh)
    exact hj (show cut.rho (r j * v) * _ = 0 by rw [hz, mul_zero])

private theorem log_three_quarters_le {r : ℝ} (hr : 1 ≤ r) :
    Real.log (2 + r) ^ (3 / 4 : ℝ) ≤ 12 * r ^ (3 / 16 : ℝ) := by
  have hlog : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have h2r : 0 ≤ 2 + r := by linarith
  have hlog' : Real.log (2 + r) ≤ 12 * r ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (2 + r) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := Real.log_le_rpow_div h2r (by norm_num)
      _ = 4 * (2 + r) ^ (1 / 4 : ℝ) := by ring
      _ ≤ 4 * (3 * r) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2r (by linarith) (by norm_num)) (by norm_num)
      _ = 4 * (3 : ℝ) ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) := by rw [Real.mul_rpow (by norm_num) hr']; ring
      _ ≤ _ := by
        have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
          (show (1 / 4 : ℝ) ≤ 1 by norm_num)
        rw [Real.rpow_one] at h
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr' _)
  calc
    _ ≤ (12 * r ^ (1 / 4 : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hlog hlog' (by norm_num)
    _ = (12 : ℝ) ^ (3 / 4 : ℝ) * r ^ (3 / 16 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr' _), ← Real.rpow_mul hr']
      congr 2
      norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr' _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ 12 by norm_num) (show (3 / 4 : ℝ) ≤ 1 by norm_num)

private theorem whiteRatio_le (r : ℝ) (d : Fin 3 → ℝ) (hr : 1 ≤ r) (hd : ∀ j, 0 < d j)
    (hu : ∀ j, r * d j ≤ 2) (hl : ∀ j, 1 ≤ r * Real.sqrt (Real.log (2 + r)) * d j)
    (i : Fin 3) :
    (∑ j, d j) / Real.sqrt (∏ j, d j) ≤ 144 * (d i) ^ (-(11 / 16) : ℝ) := by
  let P := ∏ j, d j
  let b := Real.log (2 + r)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hb : 0 ≤ b := Real.log_nonneg (by linarith)
  have hP : 0 < P := Finset.prod_pos fun j _ => hd j
  have hprod : 1 ≤ (r * Real.sqrt b) ^ (3 : ℕ) * P := by
    calc
      1 ≤ ∏ j, r * Real.sqrt b * d j := Finset.one_le_prod₀ fun j _ => hl j
      _ = _ := by simp [P, Finset.prod_mul_distrib]
  have hsqrt : 1 ≤ (r ^ (3 / 2 : ℝ) * b ^ (3 / 4 : ℝ)) * Real.sqrt P := by
    have h := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_one, Real.sqrt_mul (pow_nonneg (by positivity) _),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hr'.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hb] at h
    norm_num at h
    exact h
  have hsum : r * (∑ j, d j) ≤ 6 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j _ => hu j)).trans_eq (by norm_num)
  have hk : (∑ j, d j) / Real.sqrt P ≤ 6 * (r ^ (1 / 2 : ℝ) * b ^ (3 / 4 : ℝ)) := by
    apply (div_le_iff₀ (Real.sqrt_pos_of_pos hP)).mpr
    apply (mul_le_mul_iff_right₀ hr').mp
    refine hsum.trans ?_
    calc
      6 ≤ 6 * ((r ^ (3 / 2 : ℝ) * b ^ (3 / 4 : ℝ)) * Real.sqrt P) :=
        le_mul_of_one_le_right (by norm_num) hsqrt
      _ = _ := by
        rw [show r ^ (3 / 2 : ℝ) = r * r ^ (1 / 2 : ℝ) by
          calc
            _ = r ^ ((1 : ℝ) + 1 / 2) := by norm_num
            _ = _ := by rw [Real.rpow_add hr', Real.rpow_one]]
        ring
  have hri : r ≤ 2 / d i := (le_div_iff₀ (hd i)).mpr (hu i)
  calc
    _ ≤ 6 * (r ^ (1 / 2 : ℝ) * b ^ (3 / 4 : ℝ)) := hk
    _ ≤ 6 * (r ^ (1 / 2 : ℝ) * (12 * r ^ (3 / 16 : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (log_three_quarters_le hr) (Real.rpow_nonneg hr'.le _)) (by norm_num)
    _ = 72 * r ^ (11 / 16 : ℝ) := by
      calc
        _ = 72 * (r ^ (1 / 2 : ℝ) * r ^ (3 / 16 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hr']; norm_num
    _ ≤ 72 * (2 / d i) ^ (11 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le hri (by norm_num)) (by norm_num)
    _ ≤ _ := by
      rw [Real.div_rpow (by norm_num) (hd i).le, div_eq_mul_inv, ← Real.rpow_neg (hd i).le, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hd i).le _)
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (11 / 16 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h
      linarith

def whiteLegMajorant (n : ℕ) (k : Space3) : ℝ :=
  if ‖k‖ ≤ 2 / (2 : ℝ) ^ n then ‖k‖ ^ (-(11 / 16) : ℝ) else 0

theorem whiteLegMajorant_nonneg (n : ℕ) (k : Space3) : 0 ≤ whiteLegMajorant n k := by
  unfold whiteLegMajorant
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- Retain the original dyadic weight and improve the one-leg singularity
from inverse radius to the power eleven sixteenths. -/
theorem dyadic_whiteLegMajorant (cut : ShearCut) (k : Shell 3) (i : Fin 3) :
    cut.weight k * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) ≤ 144 * whiteLegMajorant cut.first (k i) := by
  by_cases hw : cut.weight k = 0
  · rw [hw, zero_mul, zero_div]
    exact mul_nonneg (by norm_num) (whiteLegMajorant_nonneg cut.first _)
  · obtain ⟨r, hfirst, hu, hl⟩ := survivingScale cut k hw
    have hr : 1 ≤ r := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hfirst
    have hd (j : Fin 3) : 0 < ‖k j‖ := norm_pos_iff.mpr ((weight_small cut k hw).2 j)
    have hmem : ‖k i‖ ≤ 2 / (2 : ℝ) ^ cut.first := by
      rw [le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ cut.first)]
      exact (mul_le_mul_of_nonneg_left hfirst (norm_nonneg _)).trans (by simpa only [mul_comm] using hu i)
    rw [whiteLegMajorant, ite_eq_left hmem, mul_div_assoc]
    exact (mul_le_of_le_one_left (div_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (k j))
      (Real.sqrt_nonneg _)) (weight_bounds cut k).2).trans
        (whiteRatio_le r (fun j => ‖k j‖) hr hd hu (fun j => (hl j).le) i)

theorem measurable_whiteLegMajorant (n : ℕ) : Measurable (whiteLegMajorant n) := by
  unfold whiteLegMajorant
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) measurable_const

/-- The strengthened one-leg majorant is square-integrable even after
applying every cut-field label weight. -/
theorem whiteLegMajorant_weight_memLp (n m : ℕ) :
    MemLp (fun k => labelWeight m k * whiteLegMajorant n k) 2 volume := by
  let W (k : Space3) := labelWeight m k * whiteLegMajorant n k
  have hW : Measurable W := (LabelBounds.measurable_labelWeight m).mul (measurable_whiteLegMajorant n)
  have hball : IntegrableOn (fun k => W k ^ 2) (Metric.ball 0 3) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := ((3 : ℝ) ^ m * 3) ^ 2) (α := 23 / 8)
      (by norm_num) (by norm_num) _ (hW.pow_const 2).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun k => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hk : ‖k‖ ≤ 2 / (2 : ℝ) ^ n
    · have hr : ‖k‖ ≤ 2 := by
        apply hk.trans
        rw [div_le_iff₀ (by positivity)]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
      by_cases hzero : k = 0
      · subst k
        norm_num [W, labelWeight, whiteLegMajorant, Real.zero_rpow]
      have hp := norm_pos_iff.mpr hzero
      have hpow : ‖k‖ ^ (3 / 4 : ℝ) ≤ 2 := by
        refine (Real.rpow_le_rpow hp.le hr (by norm_num)).trans ?_
        simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ) ≤ 2 by norm_num) (show (3 / 4 : ℝ) ≤ 1 by norm_num))
      have hprod : (1 + ‖k‖ ^ (-(3 / 4) : ℝ)) * ‖k‖ ^ (-(11 / 16) : ℝ) =
          (‖k‖ ^ (3 / 4 : ℝ) + 1) * ‖k‖ ^ (-(23 / 16) : ℝ) := by
        rw [add_mul, one_mul, ← Real.rpow_add hp, add_mul, one_mul, ← Real.rpow_add hp]
        norm_num
      have hWle : W k ≤ ((3 : ℝ) ^ m * 3) * ‖k‖ ^ (-(23 / 16) : ℝ) := by
        dsimp only [W]
        rw [labelWeight, whiteLegMajorant, ite_eq_left hk, mul_assoc,
          show (-3 / 4 : ℝ) = -(3 / 4) by ring, hprod, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
          (by positivity) (by positivity)
      have hW₀ : 0 ≤ W k := by
        dsimp only [W]
        apply mul_nonneg _ (whiteLegMajorant_nonneg n k)
        unfold labelWeight
        positivity
      refine (pow_le_pow_left₀ hW₀ hWle 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (‖k‖ ^ (-(23 / 16) : ℝ)) 2,
        ← Real.rpow_mul hp.le]
      norm_num
    · rw [show W k = 0 by simp [W, whiteLegMajorant, hk], zero_pow (by decide)]
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsupport : (Metric.ball (0 : Space3) 3).indicator (fun k => W k ^ 2) = fun k => W k ^ 2 := by
    funext k
    by_cases hk : k ∈ Metric.ball (0 : Space3) 3
    · exact Set.indicator_of_mem hk _
    · have he : ¬ ‖k‖ ≤ 2 / (2 : ℝ) ^ n := by
        intro hsmall
        apply hk
        apply mem_ball_zero_iff.mpr
        apply hsmall.trans_lt
        rw [div_lt_iff₀ (by positivity)]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
      simp [Set.indicator_of_notMem hk, W, whiteLegMajorant, he]
  refine (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mpr ?_
  rw [← hsupport]
  exact hball.integrable_indicator Metric.isOpen_ball.measurableSet

end QG.Scalar.Geometry
