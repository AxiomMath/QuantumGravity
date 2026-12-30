import QG.Boson.DyadicBound

/-! An outgoing comoving weight bound on each shell of the physical cut. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private cutoff_scale from QG.Boson.DyadicBound

private theorem scale_log_weight {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    a ^ 2 * Real.log (2 + 2 * L / a) ≤ a ^ 2 * Real.log (2 + 2 * L) + 1 := by
  by_cases hlo : a < 1
  · have hdiv : 2 + 2 * L / a ≤ (2 + 2 * L) * (1 / a) := by
      rw [mul_one_div, le_div_iff₀ ha]
      have he : (2 + 2 * L / a) * a = 2 * a + 2 * L := by
        rw [add_mul, div_mul_cancel₀ _ ha.ne']
      rw [he]
      linarith
    have hlog := Real.log_le_log (by positivity : 0 < 2 + 2 * L / a) hdiv
    rw [Real.log_mul (by positivity : (2 + 2 * L : ℝ) ≠ 0) (by positivity : (1 / a : ℝ) ≠ 0)] at hlog
    calc
      _ ≤ a ^ 2 * (Real.log (2 + 2 * L) + Real.log (1 / a)) :=
        mul_le_mul_of_nonneg_left hlog (sq_nonneg a)
      _ = a ^ 2 * Real.log (2 + 2 * L) + a ^ 2 * Real.log (1 / a) := by ring
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ a ^ 2 * (1 / a) := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / a)).trans (by linarith))
            (sq_nonneg a)
          _ = a := by field_simp
          _ ≤ 1 := hlo.le
  · have hd : 2 * L / a ≤ 2 * L := div_le_self (by positivity) (le_of_not_gt hlo)
    have hdiv : 2 + 2 * L / a ≤ 2 + 2 * L := by linarith
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdiv) (sq_nonneg a)).trans
      (le_add_of_nonneg_right zero_le_one)

/-- Rescaling the actual cut by a positive length gives a uniform bound on
any outgoing squared radius in terms of the incoming radius and the logarithm
of that length. The estimate is uniform in the cutoff, shell and permutation. -/
theorem resetShell_comovingRadius_sq (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (k : Shell 3) (hk : cut.weight k ≠ 0) (i j : Fin 3) :
    (L * ‖k j‖) ^ 2 ≤ 4 * ((L * ‖k i‖) ^ 2 * Real.log (2 + 2 * L) + 1) := by
  obtain ⟨r, hr, hup, hlo⟩ := cutoff_scale cut k hk
  have hr' : 0 < r := (by positivity : 0 < (2 : ℝ) ^ cut.first).trans_le hr
  have hi : 0 < ‖k i‖ := by
    by_contra! hi
    have hzero := le_antisymm hi (norm_nonneg _)
    have h := hlo i
    rw [hzero, mul_zero] at h
    linarith
  let a := L * ‖k i‖
  have ha : 0 < a := mul_pos hL hi
  have hrc : r ≤ 2 * L / a := by
    rw [le_div_iff₀ ha]
    change r * (L * ‖k i‖) ≤ 2 * L
    rw [mul_left_comm, mul_comm 2 L]
    exact mul_le_mul_of_nonneg_left (hup i) hL.le
  have hlog : Real.log (2 + r) ≤ Real.log (2 + 2 * L / a) :=
    Real.log_le_log (by positivity) (by linarith)
  have hj : ‖k j‖ ≤ 2 * (‖k i‖ * Real.sqrt (Real.log (2 + r))) := by
    apply (mul_le_mul_iff_right₀ hr').mp
    calc
      _ ≤ 2 := hup j
      _ ≤ _ := by linarith [hlo i]
  have hscaled : L * ‖k j‖ ≤ 2 * a * Real.sqrt (Real.log (2 + 2 * L / a)) := by
    calc
      _ ≤ L * (2 * (‖k i‖ * Real.sqrt (Real.log (2 + r)))) :=
        mul_le_mul_of_nonneg_left hj hL.le
      _ = 2 * a * Real.sqrt (Real.log (2 + r)) := by dsimp [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (by positivity)
  have hquot : 0 ≤ 2 * L / a := by positivity
  have hpos : 0 ≤ Real.log (2 + 2 * L / a) := Real.log_nonneg (by linarith)
  calc
    _ ≤ (2 * a * Real.sqrt (Real.log (2 + 2 * L / a))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hscaled 2
    _ = 4 * (a ^ 2 * Real.log (2 + 2 * L / a)) := by
      rw [mul_pow, Real.sq_sqrt hpos, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_log_weight ha hL) (by norm_num)


/-- On the actual support, the square of the rational white-symbol majorant
has at most one inverse power of the chosen incoming radius. Choosing the
dyadic scale before the estimate retains the logarithmic power. -/
theorem resetShell_symbol_sq (cut : ShearCut) (k : Shell 3) (hk : cut.weight k ≠ 0)
    (i : Fin 3) :
    (cut.weight k * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖)) ^ 2 ≤
      (72 / ‖k i‖) * (Real.sqrt (Real.log (2 + 2 / ‖k i‖))) ^ 3 := by
  obtain ⟨r, hr, hup, hlo⟩ := cutoff_scale cut k hk
  have hr' : 0 < r := (by positivity : 0 < (2 : ℝ) ^ cut.first).trans_le hr
  have hd (j : Fin 3) : 0 < ‖k j‖ := norm_pos_iff.mpr ((weight_small cut k hk).2 j)
  let ell := Real.sqrt (Real.log (2 + r))
  let p := ∏ j, ‖k j‖
  let s := ∑ j, ‖k j‖
  have hp : 0 < p := Finset.prod_pos fun j _ => hd j
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => norm_nonneg (k j)
  have hsum : r * s ≤ 6 := by
    unfold s
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => hup j).trans_eq (by norm_num)
  have hprod : 1 ≤ (r * ell) ^ 3 * p := by
    calc
      1 ≤ ∏ j, r * ell * ‖k j‖ := Finset.one_le_prod₀ fun j _ => (hlo j).le
      _ = _ := by simp [p, Finset.prod_mul_distrib]
  have hratio : (s / Real.sqrt p) ^ 2 ≤ 36 * r * ell ^ 3 := by
    rw [div_pow, Real.sq_sqrt hp.le, div_le_iff₀ hp]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < r ^ 2)).mp
    calc
      r ^ 2 * s ^ 2 = (r * s) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ (6 : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg hr'.le hs) hsum 2
      _ ≤ 36 * ((r * ell) ^ 3 * p) := by linarith
      _ = _ := by ring
  have hrc : r ≤ 2 / ‖k i‖ := (le_div_iff₀ (hd i)).mpr (hup i)
  have hlog : Real.log (2 + r) ≤ Real.log (2 + 2 / ‖k i‖) :=
    Real.log_le_log (by positivity) (by linarith)
  have hw₀ := (weight_bounds cut k).1
  have hw₁ := (weight_bounds cut k).2
  calc
    _ ≤ (s / Real.sqrt p) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_div_assoc]
      exact mul_le_of_le_one_left (by positivity) hw₁
    _ ≤ 36 * r * ell ^ 3 := hratio
    _ ≤ 36 * (2 / ‖k i‖) * (Real.sqrt (Real.log (2 + 2 / ‖k i‖))) ^ 3 := by
      gcongr
      exact Real.sqrt_le_sqrt hlog
    _ = _ := by ring

end QG.Scalar.Laboratory
