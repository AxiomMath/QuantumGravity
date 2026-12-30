import QG.Oscillator.Filters
import QG.Oscillator.GuardRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The truncated guard dominates the smaller of a polynomial and a growth weight. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Oscillator

private theorem guardTerm_lower (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (k m : ℕ) :
    b ^ (2 * k) / ((2 * k).factorial : ℝ) * (2 * (m : ℝ) + 1) ^ k ≤
      guardTerm s b k m := by
  have h : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ h (Nat.le_add_left k s)).trans (modeEigen_lower (s + k) m))
    (by positivity)

private theorem eventually_guard1_exp (s : ℕ) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∀ᶠ l : ℕ in atTop, Real.exp ((b / 2) * Real.sqrt (1 + (m : ℝ))) / 2 ≤ guard1 s b l m := by
  let x := b * Real.sqrt (2 * (m : ℝ) + 1)
  let p (k : ℕ) := x ^ (2 * k) / ((2 * k).factorial : ℝ)
  have harg : (b / 2) * Real.sqrt (1 + (m : ℝ)) ≤ x := by
    have hroot : Real.sqrt (1 + (m : ℝ)) ≤ Real.sqrt (2 * (m : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
    calc
      _ ≤ b * Real.sqrt (1 + (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ x := mul_le_mul_of_nonneg_left hroot hb.le
  have hlt : Real.exp ((b / 2) * Real.sqrt (1 + (m : ℝ))) / 2 < Real.cosh x := by
    rw [Real.cosh_eq]
    exact div_lt_div_of_pos_right ((Real.exp_le_exp.mpr harg).trans_lt
      (lt_add_of_pos_right _ (Real.exp_pos _))) (by norm_num)
  have hsum : Tendsto (fun l : ℕ => ∑ k ∈ Finset.range (l + 1), p k) atTop (𝓝 (Real.cosh x)) :=
    (Real.hasSum_cosh x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have he :
      ∀ᶠ l : ℕ in atTop, Real.exp ((b / 2) * Real.sqrt (1 + (m : ℝ))) / 2 <
        ∑ k ∈ Finset.range (l + 1), p k := hsum (Ioi_mem_nhds hlt)
  filter_upwards [he] with l hl
  refine hl.le.trans (Finset.sum_le_sum fun k _ => ?_)
  have hx : Real.sqrt (2 * (m : ℝ) + 1) ^ (2 * k) = (2 * (m : ℝ) + 1) ^ k := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  calc
    p k = b ^ (2 * k) / ((2 * k).factorial : ℝ) * (2 * (m : ℝ) + 1) ^ k := by
      dsimp only [p, x]
      rw [mul_pow, hx, mul_div_right_comm]
    _ ≤ guardTerm s b k m := guardTerm_lower s hb.le k m

private theorem growth_le_coord_exp {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (m : Occupation n) :
    growth a m ≤ ∏ i, Real.exp (a * Real.sqrt (1 + (m i : ℝ))) := by
  rw [growth, ← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _), ?_⟩
  have hs (i : Fin n) : Real.sqrt (1 + (m i : ℝ)) ^ 2 = 1 + (m i : ℝ) :=
    Real.sq_sqrt (by positivity)
  calc
    shiftLevel m ≤ ∑ i : Fin n, (1 + (m i : ℝ)) := by
      simp only [shiftLevel, level, Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact add_le_add (by exact_mod_cast hn) le_rfl
    _ = ∑ i : Fin n, Real.sqrt (1 + (m i : ℝ)) ^ 2 := by simp only [hs]
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)

private theorem guard_prod_large {n : ℕ} (hn : 0 < n) (s : ℕ) {b : ℝ} (hb : 0 < b)
    (d l : ℕ) (hdl : d ≤ l) (m : Occupation n) :
    (b ^ (2 * d) / ((2 * d).factorial : ℝ) / (n : ℝ) ^ d) * shiftLevel m ^ d ≤
      ∏ i, guard1 s b l (m i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  let w := b ^ (2 * d) / ((2 * d).factorial : ℝ)
  let u := 2 * (m i : ℝ) + 1
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlevel : (level m : ℝ) ≤ (n : ℝ) * (m i : ℝ) := by
    rw [level, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin n, (m i : ℝ) := Finset.sum_le_sum fun j hj => Nat.cast_le.mpr (hmax j hj)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hshift : shiftLevel m ≤ (n : ℝ) * u := by
    have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hterm : 0 ≤ (n : ℝ) * (m i : ℝ) := by positivity
    dsimp [shiftLevel, u]
    nlinarith
  have hterm : w * u ^ d ≤ guard1 s b l (m i) := by
    refine (guardTerm_lower s hb.le d (m i)).trans ?_
    exact Finset.single_le_sum (fun k _ => guardTerm_nonneg s hb.le k (m i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hdl))
  have hprod : guard1 s b l (m i) ≤ ∏ j, guard1 s b l (m j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => guard1 s b l (m j)) hi]
    have hg : 1 ≤ guard1 s b l (m i) := guard1_ge_one s hb.le l (m i)
    exact le_mul_of_one_le_right (zero_le_one.trans hg)
      (Finset.one_le_prod₀ fun j _ => guard1_ge_one s hb.le l (m j))
  change (w / (n : ℝ) ^ d) * shiftLevel m ^ d ≤ _
  calc
    _ ≤ (w / (n : ℝ) ^ d) * ((n : ℝ) * u) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shiftLevel_pos m).le hshift _) (by positivity)
    _ = w * u ^ d := by
      rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn'.ne')]
    _ ≤ _ := hterm.trans hprod

/-- A single truncation dominates both the bounded-occupation growth estimate
and the polynomial estimate at high occupations. -/
theorem guard_dominate {n : ℕ} (hn : 0 < n) (s : ℕ) {b ε C : ℝ}
    (hb : 0 < b) (he : 0 < ε) (hC : 0 < C) (k : ℕ) :
    ∃ l : ℕ, ∀ m : Occupation n,
      min (C * shiftLevel m ^ k) (ε * growth (b / 2) m) ≤
        (2 : ℝ) ^ (n + 1) * ε * (∏ i, guard1 s b l (m i)) := by
  let d := k + 1
  let c := b ^ (2 * d) / ((2 * d).factorial : ℝ) / (n : ℝ) ^ d
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨R, hR⟩ := exists_nat_ge (C / (ε * c))
  have hfin : ∀ᶠ l : ℕ in atTop, ∀ q ∈ Finset.range (R + 1),
      Real.exp ((b / 2) * Real.sqrt (1 + (q : ℝ))) / 2 ≤ guard1 s b l q :=
    (Finset.eventually_all _).mpr (fun q _ => eventually_guard1_exp s hb q)
  obtain ⟨l, hl, hbounded⟩ := ((eventually_ge_atTop d).and hfin).exists
  have hfactor : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  refine ⟨l, fun m => ?_⟩
  by_cases hm : level m ≤ R
  · have hprod : (∏ i : Fin n, Real.exp ((b / 2) * Real.sqrt (1 + (m i : ℝ)))) ≤
        (2 : ℝ) ^ n * ∏ i, guard1 s b l (m i) := by
      calc
        _ ≤ ∏ i, (2 : ℝ) * guard1 s b l (m i) := by
          apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          intro i _
          have hmem : m i ∈ Finset.range (R + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le ((occupation_le_level m i).trans hm))
          simpa only [mul_comm (2 : ℝ)] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp
            (hbounded (m i) hmem)
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hP : 0 ≤ ∏ i, guard1 s b l (m i) :=
      Finset.prod_nonneg (fun i _ => zero_le_one.trans (guard1_ge_one s hb.le l (m i)))
    calc
      _ ≤ ε * growth (b / 2) m := min_le_right _ _
      _ ≤ ε * ((2 : ℝ) ^ n * ∏ i, guard1 s b l (m i)) :=
        mul_le_mul_of_nonneg_left ((growth_le_coord_exp hn (by positivity) m).trans hprod) he.le
      _ = (2 : ℝ) ^ n * ε * ∏ i, guard1 s b l (m i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ n))
          he.le) hP
  · have hlarge : C ≤ ε * c * shiftLevel m := by
      have hm' : (R : ℝ) ≤ level m := by exact_mod_cast (le_of_lt (lt_of_not_ge hm))
      have hD : C / (ε * c) ≤ shiftLevel m :=
        hR.trans (hm'.trans (le_add_of_nonneg_left zero_le_one))
      simpa only [mul_comm (shiftLevel m) (ε * c)] using
        (div_le_iff₀ (mul_pos he hc)).mp hD
    have hpow : 0 ≤ shiftLevel m ^ k := pow_nonneg (shiftLevel_pos m).le _
    have htail : C * shiftLevel m ^ k ≤ ε * ∏ i, guard1 s b l (m i) := by
      calc
        _ ≤ ε * c * shiftLevel m * shiftLevel m ^ k := mul_le_mul_of_nonneg_right hlarge hpow
        _ = ε * (c * shiftLevel m ^ d) := by dsimp only [d]; rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (guard_prod_large hn s hb d l hl m) he.le
    calc
      _ ≤ C * shiftLevel m ^ k := min_le_left _ _
      _ ≤ (2 : ℝ) ^ (n + 1) * (C * shiftLevel m ^ k) :=
        le_mul_of_one_le_left (mul_nonneg hC.le hpow) hfactor
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left htail (by positivity)

end QG.Oscillator
