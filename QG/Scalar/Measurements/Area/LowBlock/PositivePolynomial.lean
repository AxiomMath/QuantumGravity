import QG.Scalar.Measurements.Area.LowBlock.TransitionGlue
import Mathlib.Analysis.Analytic.Binomial

/-! Polynomial reciprocal and square-root estimates on positive intervals. -/

noncomputable section

open Finset Polynomial

namespace QG.Scalar.Measurements.Area.LowBlock

private def halfChoose (j : ℕ) : ℝ := Ring.choose ((1/2 : ℝ) + j - 1) j

private theorem halfChoose_bounds (j : ℕ) : 0 ≤ halfChoose j ∧ halfChoose j ≤ 1 := by
  induction j with
  | zero => simp [halfChoose]
  | succ j ih =>
    have h := Ring.choose_smul_choose ((1/2 : ℝ)+(j+1)-1) (n := j+1) (k := 1) (by omega)
    have he : ((j : ℝ)+1)*halfChoose (j+1) = ((j : ℝ)+1/2)*halfChoose j := by
      rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
        show j+1-1 = j by omega] at h
      simpa only [halfChoose, Nat.cast_add, Nat.cast_one, show (1/2 : ℝ)+(j+1)-1 = j+1/2 by ring,
        show (1/2 : ℝ)+j-1 = j+1/2-1 by ring] using h
    have hnonneg : 0 ≤ (j : ℝ)+1/2 := by positivity
    have hpos : 0 < (j : ℝ)+1 := by positivity
    refine ⟨nonneg_of_mul_nonneg_right ?_ hpos, le_of_mul_le_mul_left ?_ hpos⟩
    · rw [he]; exact mul_nonneg hnonneg ih.1
    · calc
        _ = ((j : ℝ)+1/2)*halfChoose j := he
        _ ≤ ((j : ℝ)+1/2)*1 := mul_le_mul_of_nonneg_left ih.2 hnonneg
        _ ≤ _ := by linarith

private theorem halfChoose_hasSum {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    HasSum (fun j : ℕ => halfChoose j*t^j) (1/Real.sqrt (1-t)) := by
  have hb : t ∈ Metric.eball (0 : ℝ) 1 := by
    simp [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, Real.nnnorm_of_nonneg ht]
    exact_mod_cast ht'
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2 : ℝ)).hasSum_sub hb
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, halfChoose, Real.sqrt_eq_rpow,
    smul_eq_mul, mul_comm] using hs

private theorem halfChoose_tail {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (k : ℕ) :
    0 ≤ 1/Real.sqrt (1-t) - ∑ j ∈ range k, halfChoose j*t^j ∧
      1/Real.sqrt (1-t) - ∑ j ∈ range k, halfChoose j*t^j ≤ t^k/(1-t) := by
  have hs := (hasSum_nat_add_iff' k).2 (halfChoose_hasSum ht ht')
  have hs' : HasSum (fun j : ℕ => halfChoose (k+j)*t^(k+j))
      (1/Real.sqrt (1-t)-∑ j ∈ range k, halfChoose j*t^j) := by
    simpa only [Nat.add_comm] using hs
  refine ⟨hs'.nonneg fun j => mul_nonneg (halfChoose_bounds _).1 (pow_nonneg ht _), ?_⟩
  have href := (hasSum_geometric_of_lt_one ht ht').mul_left (t^k)
  rw [← div_eq_mul_inv] at href
  refine hasSum_le (fun j => ?_) hs' href
  rw [← pow_add]
  exact mul_le_of_le_one_left (pow_nonneg ht _) (halfChoose_bounds _).2

private def halfPolynomial (k : ℕ) : ℝ[X] := ∑ j ∈ range k, C (halfChoose j) * X^j

private theorem halfPolynomial_degree (k : ℕ) : (halfPolynomial k).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  exact fun j hj => (natDegree_C_mul_le _ _).trans
    ((natDegree_X_pow_le _).trans (mem_range.mp hj).le)

private theorem halfPolynomial_eval (k : ℕ) (t : ℝ) :
    (halfPolynomial k).eval t = ∑ j ∈ range k, halfChoose j*t^j := by
  simp [halfPolynomial, eval_finsetSum]

private theorem scaled_tail {L U x : ℝ} (hL : 0 < L) (hx₁ : L ≤ x) (hx₂ : x ≤ U) (k : ℕ) :
    (1-x/U)^k ≤ Real.exp (-(k : ℝ)*(L/U)) := by
  have hU := hL.trans_le (hx₁.trans hx₂)
  rw [show -(k : ℝ)*(L/U) = (k : ℝ)*(-(L/U)) by ring, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hU).mpr hx₂)) ?_ _
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hx₁ hU.le) 1).trans (Real.one_sub_le_exp_neg _)

theorem exists_sqrtPolynomial {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k+1 ∧ ∀ x ∈ Set.Icc L U,
      |p.eval x-Real.sqrt x| ≤ Real.sqrt U * Real.exp (-(k : ℝ)*(L/U)) := by
  let r : ℝ[X] := 1-C U⁻¹ * X
  let p : ℝ[X] := C (Real.sqrt U)⁻¹ * X * (halfPolynomial k).comp r
  have hr : r.natDegree ≤ 1 := (natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hdeg : p.natDegree ≤ k+1 := (natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    (natDegree_comp_le.trans ((Nat.mul_le_mul (halfPolynomial_degree k) hr).trans_eq (Nat.mul_one _))))).trans_eq
      (Nat.add_comm _ _)
  refine ⟨p, hdeg, ?_⟩
  intro x hx
  have hU := hL.trans_le hLU
  have hx₀ := hL.trans_le hx.1
  let t := 1-x/U
  have ht₀ : 0 ≤ t := sub_nonneg.mpr ((div_le_one hU).mpr hx.2)
  have ht₁ : t < 1 := by dsimp [t]; linarith [div_pos hx₀ hU]
  have ht : 1-t = x/U := by dsimp [t]; ring
  have hval : p.eval x = x/Real.sqrt U * ∑ j ∈ range k, halfChoose j*t^j := by
    simp only [p, r, t, eval_mul, eval_comp, eval_C, eval_X, eval_sub, eval_one,
      halfPolynomial_eval, div_eq_mul_inv, mul_comm U⁻¹, mul_comm (Real.sqrt U)⁻¹]
  have htrue : Real.sqrt x = x/Real.sqrt U * (1/Real.sqrt (1-t)) := by
    rw [ht, Real.sqrt_div hx₀.le]
    have hs := Real.sq_sqrt hx₀.le
    field_simp
    exact hs
  rw [hval, htrue, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonpos (sub_nonpos.mpr ((sub_nonneg.mp (halfChoose_tail ht₀ ht₁ k).1))), neg_sub]
  calc
    _ ≤ x/Real.sqrt U * (t^k/(1-t)) := mul_le_mul_of_nonneg_left (halfChoose_tail ht₀ ht₁ k).2 (by positivity)
    _ = Real.sqrt U*t^k := by
      rw [ht]
      field_simp
      rw [Real.sq_sqrt hU.le]
      exact mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_tail hL hx.1 hx.2 k) (Real.sqrt_nonneg _)

theorem exists_inversePolynomial {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k+1 ∧ ∀ x ∈ Set.Icc L U,
      |p.eval x-x⁻¹| ≤ L⁻¹ * Real.exp (-(k : ℝ)*(L/U)) := by
  let r : ℝ[X] := 1-C U⁻¹ * X
  let p : ℝ[X] := C U⁻¹ * (geometricPolynomial k).comp r
  have hr : r.natDegree ≤ 1 := (natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  refine ⟨p, ((natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
    ((Nat.mul_le_mul (geometricPolynomial_degree k) hr).trans_eq (Nat.mul_one _)))).trans (Nat.le_succ _), ?_⟩
  intro x hx
  have hU := hL.trans_le hLU
  have hx₀ := hL.trans_le hx.1
  let t := 1-x/U
  have ht₀ : 0 ≤ t := sub_nonneg.mpr ((div_le_one hU).mpr hx.2)
  have he : x*p.eval x = 1-t^k := by
    simp only [p, r, eval_mul, eval_comp, eval_C, eval_X, eval_sub, eval_one, ← mul_assoc,
      mul_comm U⁻¹ x, ← div_eq_mul_inv]
    change x/U * (geometricPolynomial k).eval t = 1-t^k
    rw [geometricPolynomial_eval, show x/U = 1-t by dsimp [t]; ring, mul_comm]
    exact geom_sum_mul_neg t k
  have hdiff : p.eval x-x⁻¹ = -(x⁻¹*t^k) := by
    apply mul_left_cancel₀ hx₀.ne'
    rw [mul_sub, he, mul_inv_cancel₀ hx₀.ne', mul_neg, ← mul_assoc, mul_inv_cancel₀ hx₀.ne', one_mul]
    ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx₀.le) (pow_nonneg ht₀ _))]
  exact mul_le_mul ((inv_le_inv₀ hx₀ hL).mpr hx.1) (scaled_tail hL hx.1 hx.2 k)
    (pow_nonneg ht₀ _) (inv_nonneg.mpr hL.le)

end QG.Scalar.Measurements.Area.LowBlock
