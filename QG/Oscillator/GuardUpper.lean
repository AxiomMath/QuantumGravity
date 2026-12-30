import QG.Oscillator.Recurrence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! An exponential upper bound for the one-mode truncated guard. -/

noncomputable section

namespace QG.Oscillator

/-- The `k`th term in the one-mode guard at occupation `m`. -/
def guardTerm (s : ℕ) (b : ℝ) (k m : ℕ) : ℝ :=
  b ^ (2 * k) / ((2 * k).factorial : ℝ) * modeEigen (s + k) m

/-- The one-mode guard truncated at degree `l`. -/
def guard1 (s : ℕ) (b : ℝ) (l m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (l + 1), guardTerm s b k m

abbrev guardDegree (s : ℕ) : ℝ := 1 + 2 * (s : ℝ) ^ 2

theorem guardTerm_nonneg (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (k m : ℕ) :
    0 ≤ guardTerm s b k m := by
  have he := modeEigen_nonneg (s + k) m
  unfold guardTerm
  positivity

private theorem modeEigen_step_upper (j m : ℕ) :
    modeEigen (j + 1) m ≤
      (2 * (m : ℝ) + 1 + (j : ℝ) ^ 2 / (2 * (m : ℝ) + 1)) * modeEigen j m := by
  cases j with
  | zero => simp
  | succ j =>
    rw [modeEigen_step, Nat.cast_succ]
    have h : modeEigen j m ≤ modeEigen (j + 1) m / (2 * (m : ℝ) + 1) :=
      (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using modeEigen_increase j m)
    calc
      _ ≤ (2 * (m : ℝ) + 1) * modeEigen (j + 1) m +
          (j + 1 : ℝ) ^ 2 * (modeEigen (j + 1) m / (2 * (m : ℝ) + 1)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg _))
      _ = _ := by ring

private theorem guardTerm_step (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (k m : ℕ) :
    (k + 1 : ℝ) ^ 2 * guardTerm s b (k + 1) m ≤
      b ^ 2 * (guardDegree s * (2 * (m : ℝ) + 1) + 2 * (k : ℝ) ^ 2) *
        guardTerm s b k m := by
  let u : ℝ := 2 * (m : ℝ) + 1
  have hu : 1 ≤ u := le_add_of_nonneg_left (by positivity)
  have hstep := modeEigen_step_upper (s + k) m
  have hdegree : u + (s + k : ℝ) ^ 2 / u ≤ guardDegree s * u + 2 * (k : ℝ) ^ 2 := by
    refine (add_le_add le_rfl (div_le_self (sq_nonneg _) hu)).trans ?_
    unfold guardDegree
    nlinarith [sq_nonneg ((s : ℝ) - k), mul_nonneg (sq_nonneg (s : ℝ)) (sub_nonneg.mpr hu)]
  have hmode : modeEigen (s + (k + 1)) m ≤
      (guardDegree s * u + 2 * (k : ℝ) ^ 2) * modeEigen (s + k) m := by
    rw [← Nat.add_assoc]
    push_cast at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right hdegree (modeEigen_nonneg _ _))
  have hfac : ((2 * (k + 1)).factorial : ℝ) =
      ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * ((2 * k).factorial : ℝ) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hden : (k + 1 : ℝ) ^ 2 ≤ (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hratio : (k + 1 : ℝ) ^ 2 / ((2 * (k + 1)).factorial : ℝ) ≤
      1 / ((2 * k).factorial : ℝ) := by
    rw [hfac, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hden)
  unfold guardTerm
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add,
    show 2 * k + 2 = 2 * (k + 1) by omega]
  calc
    _ = (b ^ (2 * k) * b ^ 2) *
        ((k + 1 : ℝ) ^ 2 / ((2 * (k + 1)).factorial : ℝ)) * modeEigen (s + (k + 1)) m := by
      ring
    _ ≤ (b ^ (2 * k) * b ^ 2) * (1 / ((2 * k).factorial : ℝ)) *
        ((guardDegree s * u + 2 * (k : ℝ) ^ 2) * modeEigen (s + k) m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hmode
        (modeEigen_nonneg _ _) (by positivity)
    _ = _ := by dsimp only [u]; ring

private theorem guard_second_moment (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 4)
    (l m : ℕ) :
    (∑ k ∈ Finset.range (l + 1), (k : ℝ) ^ 2 * guardTerm s b k m) ≤
      4 * b ^ 2 * guardDegree s * (1 + (m : ℝ)) * guard1 s b l m := by
  let t (k : ℕ) := guardTerm s b k m
  let A := guardDegree s * (2 * (m : ℝ) + 1)
  let G := ∑ k ∈ Finset.range (l + 1), t k
  let M := ∑ k ∈ Finset.range (l + 1), (k : ℝ) ^ 2 * t k
  have ht (k : ℕ) : 0 ≤ t k := guardTerm_nonneg s hb k m
  have hG : 0 ≤ G := Finset.sum_nonneg fun k _ => ht k
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (ht k)
  have hA : 0 ≤ A := by dsimp [A, guardDegree]; positivity
  have hs : M ≤ b ^ 2 * (A * G + 2 * M) := by
    calc
      M = ∑ k ∈ Finset.range l, (k + 1 : ℝ) ^ 2 * t (k + 1) := by
        simp [M, Finset.sum_range_succ']
      _ ≤ ∑ k ∈ Finset.range l, b ^ 2 * (A * t k + 2 * ((k : ℝ) ^ 2 * t k)) := by
        apply Finset.sum_le_sum
        intro k _
        convert guardTerm_step s hb k m using 1
        dsimp only [t, A]
        ring
      _ ≤ ∑ k ∈ Finset.range (l + 1), b ^ 2 * (A * t k + 2 * ((k : ℝ) ^ 2 * t k)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ l))
          (fun k _ _ => mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hA (ht k))
            (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (ht k)))))
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hb2 : 2 * b ^ 2 ≤ 1 / 2 := by
    have he := mul_le_mul_of_nonneg_left hb' hb
    linarith [show b * (1 / 4) ≤ (1 / 4) * (1 / 4) by gcongr]
  have habsorb := mul_le_mul_of_nonneg_right hb2 hM
  have hsmall : M ≤ 2 * b ^ 2 * A * G := by linarith only [hs, habsorb]
  change M ≤ 4 * b ^ 2 * guardDegree s * (1 + (m : ℝ)) * G
  refine hsmall.trans ?_
  calc
    _ = (2 * b ^ 2 * guardDegree s * G) * (2 * (m : ℝ) + 1) := by dsimp only [A]; ring
    _ ≤ (2 * b ^ 2 * guardDegree s * G) * (2 * (1 + (m : ℝ))) := by
      gcongr
      linarith
    _ = _ := by ring

theorem guard_first_moment (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 4)
    (l m : ℕ) :
    (∑ k ∈ Finset.range (l + 1), (k : ℝ) * guardTerm s b k m) ≤
      2 * b * Real.sqrt (guardDegree s) * Real.sqrt (1 + (m : ℝ)) * guard1 s b l m := by
  let t (k : ℕ) := guardTerm s b k m
  let G := guard1 s b l m
  let M := ∑ k ∈ Finset.range (l + 1), (k : ℝ) ^ 2 * t k
  have ht (k : ℕ) : 0 ≤ t k := guardTerm_nonneg s hb k m
  have hG : 0 ≤ G := Finset.sum_nonneg fun k _ => ht k
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.range (l+1))
    (f := fun k : ℕ => (k : ℝ) ^ 2 * t k) (g := t)
      (fun k => mul_nonneg (sq_nonneg _) (ht k)) ht
  have he (k : ℕ) :
      Real.sqrt ((k : ℝ) ^ 2 * t k) * Real.sqrt (t k) = (k : ℝ) * t k := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), mul_assoc,
      Real.mul_self_sqrt (ht k)]
  simp only [he] at hcs
  calc
    _ ≤ Real.sqrt M * Real.sqrt G := hcs
    _ ≤ Real.sqrt (4 * b ^ 2 * guardDegree s * (1 + (m : ℝ)) * G) * Real.sqrt G :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (guard_second_moment s hb hb' l m))
        (Real.sqrt_nonneg _)
    _ = _ := by
      have hs : 0 ≤ guardDegree s := by unfold guardDegree; positivity
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * b ^ 2 * guardDegree s * (1 + (m : ℝ))),
        mul_assoc, Real.mul_self_sqrt hG, Real.sqrt_mul (by positivity : 0 ≤ 4 * b ^ 2 * guardDegree s),
        Real.sqrt_mul (by positivity : 0 ≤ 4 * b ^ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hb]
      norm_num [G]

private theorem guard1_zero (s l m : ℕ) : guard1 s 0 l m = modeEigen s m := by
  rw [guard1, Finset.sum_eq_single 0]
  · simp [guardTerm]
  · intro k _ hk
    simp [guardTerm, zero_pow (show 2 * k ≠ 0 by omega)]
  · simp

private theorem continuous_guard1 (s l m : ℕ) : Continuous (fun b => guard1 s b l m) := by
  unfold guard1 guardTerm
  fun_prop

private theorem guard1_deriv (s l m : ℕ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun x => guard1 s x l m)
      ((2 / b) * ∑ k ∈ Finset.range (l + 1), (k : ℝ) * guardTerm s b k m) b := by
  rw [Finset.mul_sum]
  unfold guard1
  apply HasDerivAt.fun_sum
  intro k _
  have h := (((hasDerivAt_id' b).pow (2 * k)).div_const ((2 * k).factorial : ℝ)).mul_const
    (modeEigen (s + k) m)
  convert h using 1
  · rfl
  · unfold guardTerm
    by_cases hk : k = 0
    · subst k
      simp
    · have he : b ^ (2 * k) = b ^ (2 * k - 1) * b := by
        conv_lhs => rw [show 2 * k = 2 * k - 1 + 1 by omega]
        rw [pow_succ]
      rw [he, Nat.cast_mul, Nat.cast_ofNat, mul_one]
      field_simp [hb.ne', show ((2 * k).factorial : ℝ) ≠ 0 by positivity]

theorem guard1_upper (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 4 → ∀ l m,
      guard1 s b l m ≤ modeEigen s m * Real.exp (C * b * Real.sqrt (1 + (m : ℝ))) := by
  let C := 4 * Real.sqrt (guardDegree s)
  have hC : 0 < C := by dsimp [C, guardDegree]; positivity
  refine ⟨C, hC, fun b hb hb' l m => ?_⟩
  let a := C * Real.sqrt (1 + (m : ℝ))
  let f (x : ℝ) := guard1 s x l m * Real.exp (-a * x)
  have hcont : Continuous f :=
    (continuous_guard1 s l m).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt f
        (((2 / x) * (∑ k ∈ Finset.range (l + 1), (k : ℝ) * guardTerm s x k m) -
          a * guard1 s x l m) * Real.exp (-a * x)) x := by
    have h := (guard1_deriv s l m hx).mul (((hasDerivAt_id' x).const_mul (-a)).exp)
    convert h using 1
    simp only [mul_one]
    ring
  have hnonpos (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 4) : deriv f x ≤ 0 := by
    rw [(hderiv x hx).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply sub_nonpos.mpr
    calc
      _ ≤ (2 / x) * (2 * x * Real.sqrt (guardDegree s) *
          Real.sqrt (1 + (m : ℝ)) * guard1 s x l m) :=
        mul_le_mul_of_nonneg_left (guard_first_moment s hx.le hx' l m) (by positivity)
      _ = _ := by dsimp only [a, C]; field_simp [hx.ne']; ring
  have hanti : AntitoneOn f (Set.Icc 0 (1 / 4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
    · rw [interior_Icc]
      intro x hx
      exact (hderiv x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => hnonpos x hx.1 hx.2.le
  have hval := hanti (show (0 : ℝ) ∈ Set.Icc 0 (1 / 4) by norm_num) ⟨hb, hb'⟩ hb
  change guard1 s b l m * Real.exp (-a * b) ≤ guard1 s 0 l m * Real.exp (-a * 0) at hval
  rw [guard1_zero, mul_zero, Real.exp_zero, mul_one,
    show -a * b = -(a * b) by ring, Real.exp_neg] at hval
  rw [← show a * b = C * b * Real.sqrt (1 + (m : ℝ)) by dsimp [a]; ring]
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by simpa only [div_eq_mul_inv] using hval)

end QG.Oscillator
