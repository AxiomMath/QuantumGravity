import QG.Oscillator.GuardUpper

/-! One-mode guard lower bounds and a uniform adjacent-occupation estimate. -/

noncomputable section

namespace QG.Oscillator

theorem guard1_base (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (l m : ℕ) :
    modeEigen s m ≤ guard1 s b l m := by
  have h : guardTerm s b 0 m ≤ guard1 s b l m :=
    Finset.single_le_sum (fun k _ => guardTerm_nonneg s hb k m) (by simp)
  simpa only [guardTerm, Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul, Nat.add_zero] using h

theorem guard1_ge_one (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (l m : ℕ) :
    1 ≤ guard1 s b l m := by
  have h : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  exact (one_le_pow₀ h).trans ((modeEigen_lower s m).trans (guard1_base s hb l m))

private theorem modeEigen_mono_step (j m : ℕ) : modeEigen j m ≤ modeEigen j (m + 1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [← sub_nonneg, modeEigen_diff]
    exact mul_nonneg (by positivity) (add_nonneg (modeEigen_nonneg _ _) (modeEigen_nonneg _ _))

theorem guard1_mono (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (l m : ℕ) :
    guard1 s b l m ≤ guard1 s b l (m + 1) := by
  apply Finset.sum_le_sum
  intro k _
  unfold guardTerm
  exact mul_le_mul_of_nonneg_left (modeEigen_mono_step _ _) (by positivity)

private theorem modeEigen_neighbor_bound (j m : ℕ) :
    (1 + (m : ℝ)) * (modeEigen j (m + 1) - modeEigen j m) ≤
      (j : ℝ) * (modeEigen j (m + 1) + modeEigen j m) := by
  cases j with
  | zero => simp
  | succ j =>
    have hprev (v : ℕ) (hv : m ≤ v) :
        (1 + (m : ℝ)) * modeEigen j v ≤ modeEigen (j + 1) v := by
      have hcast : (m : ℝ) ≤ v := by exact_mod_cast hv
      refine (mul_le_mul_of_nonneg_right ?_ (modeEigen_nonneg _ _)).trans
        (modeEigen_increase j v)
      linarith [Nat.cast_nonneg (α := ℝ) v]
    rw [modeEigen_diff, Nat.cast_succ]
    calc
      _ = (j + 1 : ℝ) * ((1 + (m : ℝ)) * modeEigen j (m + 1) +
          (1 + (m : ℝ)) * modeEigen j m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (hprev (m + 1) (Nat.le_succ m)) (hprev m le_rfl)) (by positivity)

private theorem guardTerm_neighbor_bound (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (k m : ℕ) :
    (1 + (m : ℝ)) * (guardTerm s b k (m + 1) - guardTerm s b k m) ≤
      ((s : ℝ) + k) * (guardTerm s b k (m + 1) + guardTerm s b k m) := by
  let w := b ^ (2 * k) / ((2 * k).factorial : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  simp only [guardTerm, ← mul_sub, ← mul_add]
  calc
    _ = w * ((1 + (m : ℝ)) * (modeEigen (s + k) (m + 1) - modeEigen (s + k) m)) := by
      dsimp only [w]; ring
    _ ≤ w * (((s + k : ℕ) : ℝ) * (modeEigen (s + k) (m + 1) + modeEigen (s + k) m)) :=
      mul_le_mul_of_nonneg_left (modeEigen_neighbor_bound (s + k) m) hw
    _ = _ := by dsimp only [w]; push_cast; ring

private theorem guard_degree_moment (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 4)
    (l m : ℕ) :
    (∑ k ∈ Finset.range (l + 1), ((s : ℝ) + k) * guardTerm s b k m) ≤
      ((s : ℝ) + 2 * b * Real.sqrt (guardDegree s) * Real.sqrt (1 + (m : ℝ))) *
        guard1 s b l m := by
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add le_rfl (guard_first_moment s hb hb' l m)

private theorem sqrt_occupation_succ_le (m : ℕ) :
    Real.sqrt (1 + ((m + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (1 + (m : ℝ)) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem guard1_neighbor_sum (s : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 4)
    (l m : ℕ) :
    Real.sqrt (1 + (m : ℝ)) * (guard1 s b l (m + 1) - guard1 s b l m) ≤
      ((s : ℝ) + Real.sqrt (guardDegree s)) * (guard1 s b l (m + 1) + guard1 s b l m) := by
  let d := Real.sqrt (1 + (m : ℝ))
  let A := (s : ℝ) + Real.sqrt (guardDegree s)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by
    have h : (1 : ℝ) ≤ 1 + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
    simpa only [d, Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hcoeff (e : ℝ) (he : e ≤ 2 * d) :
      (s : ℝ) + 2 * b * Real.sqrt (guardDegree s) * e ≤ A * d := by
    calc
      _ ≤ (s : ℝ) + 2 * b * Real.sqrt (guardDegree s) * (2 * d) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))
      _ = (s : ℝ) + (4 * b) * (Real.sqrt (guardDegree s) * d) := by ring
      _ ≤ (s : ℝ) + Real.sqrt (guardDegree s) * d :=
        add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (by linarith))
      _ ≤ _ := by
        dsimp only [A]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr hd1)]
  have hmoment₀ := (guard_degree_moment s hb hb' l m).trans
    (mul_le_mul_of_nonneg_right (hcoeff d (by linarith)) ((guard1_ge_one s hb l m).trans' zero_le_one))
  have hmoment₁ := (guard_degree_moment s hb hb' l (m + 1)).trans
    (mul_le_mul_of_nonneg_right (hcoeff _ (sqrt_occupation_succ_le m))
      ((guard1_ge_one s hb l (m + 1)).trans' zero_le_one))
  change d * (guard1 s b l (m + 1) - guard1 s b l m) ≤ A * (guard1 s b l (m + 1) + guard1 s b l m)
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    d * (d * (guard1 s b l (m + 1) - guard1 s b l m)) =
        (1 + (m : ℝ)) * (guard1 s b l (m + 1) - guard1 s b l m) := by
      rw [← mul_assoc, ← sq]
      dsimp only [d]
      rw [Real.sq_sqrt (by positivity)]
    _ = ∑ k ∈ Finset.range (l + 1), (1 + (m : ℝ)) *
          (guardTerm s b k (m + 1) - guardTerm s b k m) := by
      simp only [guard1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (l + 1), ((s : ℝ) + k) *
          (guardTerm s b k (m + 1) + guardTerm s b k m) :=
      Finset.sum_le_sum fun k _ => guardTerm_neighbor_bound s hb k m
    _ ≤ d * (A * (guard1 s b l (m + 1) + guard1 s b l m)) := by
      simp only [mul_add, Finset.sum_add_distrib]
      calc
        _ ≤ A * d * guard1 s b l (m + 1) + A * d * guard1 s b l m :=
          add_le_add hmoment₁ hmoment₀
        _ = _ := by ring

/-- The adjacent-occupation increment is at most a fixed multiple of the guard divided by
the square root of one plus occupation, uniformly in the truncation. -/
theorem guard1_ratio (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 4 → ∀ l m : ℕ,
      Real.sqrt (1 + (m : ℝ)) * (guard1 s b l (m + 1) - guard1 s b l m) ≤ C * guard1 s b l m := by
  obtain ⟨K, hK, hmode⟩ := radialEigen_upper (hbar := 1) one_pos 1 s
  obtain ⟨J, hJ, hguard⟩ := guard1_upper s
  let A := (s : ℝ) + Real.sqrt (guardDegree s)
  let M := K * ((4 * A) ^ 2) ^ s * Real.exp (J * A)
  have hA : 0 < A := by
    have hdeg : 0 < guardDegree s := by dsimp [guardDegree]; positivity
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Real.sqrt_pos.mpr hdeg)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨4 * A + 2 * A * M, by positivity, ?_⟩
  intro b hb hb' l m
  let d := Real.sqrt (1 + (m : ℝ))
  let G := guard1 s b l m
  let Gnext := guard1 s b l (m + 1)
  have hG : 1 ≤ G := guard1_ge_one s hb l m
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hincr : 0 ≤ Gnext - G := sub_nonneg.mpr (guard1_mono s hb l m)
  change d * (Gnext - G) ≤ (4 * A + 2 * A * M) * G
  by_cases hd : 2 * A ≤ d
  · have h := guard1_neighbor_sum s hb hb' l m
    change d * (Gnext - G) ≤ A * (Gnext + G) at h
    have hhalf : A * (Gnext - G) ≤ (d / 2) * (Gnext - G) :=
      mul_le_mul_of_nonneg_right (by linarith) hincr
    refine (show d * (Gnext - G) ≤ 4 * A * G by linarith only [h, hhalf]).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hG0
  · have hd' : d ≤ 2 * A := le_of_not_ge hd
    let e := Real.sqrt (1 + ((m + 1 : ℕ) : ℝ))
    have he : e ≤ 4 * A := (sqrt_occupation_succ_le m).trans (by linarith)
    have he2 : 1 + ((m + 1 : ℕ) : ℝ) ≤ (4 * A) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg (1 + ((m + 1 : ℕ) : ℝ))) he 2
      simpa only [e, Real.sq_sqrt (by positivity : 0 ≤ 1 + ((m + 1 : ℕ) : ℝ))] using h
    have hmode' : modeEigen s (m + 1) ≤ K * ((4 * A) ^ 2) ^ s :=
      (hmode (m + 1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) he2 _) hK.le)
    have hexp : J * b * e ≤ J * A := by
      have hbe : b * e ≤ A := calc
        _ ≤ b * (4 * A) := mul_le_mul_of_nonneg_left he hb
        _ ≤ (1 / 4) * (4 * A) := mul_le_mul_of_nonneg_right hb' (by positivity)
        _ = _ := by ring
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbe hJ.le
    have hnext : Gnext ≤ M :=
      (hguard b hb hb' l (m + 1)).trans (mul_le_mul hmode' (Real.exp_le_exp.mpr hexp)
        (Real.exp_pos _).le (by positivity))
    calc
      _ ≤ (2 * A) * Gnext :=
        mul_le_mul hd' (sub_le_self _ hG0) hincr (by positivity)
      _ ≤ (2 * A) * M := mul_le_mul_of_nonneg_left hnext (by positivity)
      _ ≤ (4 * A + 2 * A * M) * G :=
        (le_add_of_nonneg_left (by positivity)).trans (le_mul_of_one_le_right (by positivity) hG)

end QG.Oscillator
