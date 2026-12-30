import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Square-root exponential weights on all occupation levels. -/
noncomputable section
namespace QG.Oscillator

def damp (a : ℝ) (m : ℕ) := Real.exp (-(a * Real.sqrt m))

theorem damp_pos (a : ℝ) (m : ℕ) : 0 < damp a m := Real.exp_pos _

theorem damp_add (a b : ℝ) (m : ℕ) : damp (a+b) m = damp a m * damp b m := by
  rw [damp, damp, damp, add_mul, neg_add, Real.exp_add]

theorem damp_mul_exp (a : ℝ) (m : ℕ) : damp a m * Real.exp (a * Real.sqrt m) = 1 := by
  rw [damp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem power_damp {a : ℝ} (ha : 0 < a) (k m : ℕ) :
    (m : ℝ) ^ k * damp a m ≤ ((2*k).factorial : ℝ) / a^(2*k) := by
  have h := Real.pow_div_factorial_le_exp (a * Real.sqrt m) (by positivity) (2*k)
  rw [mul_pow, pow_mul (Real.sqrt m), Real.sq_sqrt (by positivity)] at h
  rw [damp, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h
  rwa [mul_comm, mul_comm ((2*k).factorial : ℝ)]

theorem summable_damp {a : ℝ} (ha : 0 < a) : Summable (damp a) := by
  apply (summable_nat_add_iff 1).mp
  have hs := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide))).mul_left
      (((2*2).factorial : ℝ) / a^(2*2))
  refine Summable.of_nonneg_of_le (fun n => (damp_pos _ _).le) (fun n => ?_) hs
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact power_damp ha _ _

theorem summable_power_damp {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable (fun m : ℕ => (m : ℝ)^k * damp a m) := by
  have h := half_pos ha
  have hs := (summable_damp h).mul_left (((2*k).factorial : ℝ) / (a/2)^(2*k))
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (damp_pos _ _).le) (fun n => ?_) hs
  conv_lhs => rw [← add_halves a, damp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_damp h _ _) (damp_pos _ _).le

theorem sqrt_add_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem summable_shifted_damp {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable (fun m : ℕ => (1 + (m : ℝ))^k * damp a m) := by
  have hs := ((summable_nat_add_iff 1).mpr (summable_power_damp ha k)).mul_right (Real.exp a)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (damp_pos _ _).le) (fun n => ?_) hs
  simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (n : ℝ), mul_assoc, damp, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := sqrt_add_bound (Nat.cast_nonneg (α := ℝ) n) zero_le_one
  rw [Real.sqrt_one] at h
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem summable_bounded_damp {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ} {M : ℝ}
    (hu : ∀ n, |u n| ≤ M) :
    Summable (fun n => |u n * damp a n| * Real.exp (a/2 * Real.sqrt n)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_damp (half_pos ha)).mul_left M)
  rw [abs_mul, abs_of_pos (damp_pos a n), mul_assoc,
    show damp a n * Real.exp (a/2 * Real.sqrt n) = damp (a/2) n by
      rw [damp, damp, ← Real.exp_add]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right (hu n) (damp_pos _ _).le

/-- One factorial bound pays for all derivatives, uniformly in the initial occupation. -/
theorem ladder_factorial {a : ℝ} (ha : 0 < a) (k n : ℕ) :
    (4 * Real.sqrt (n+k+1))^k ≤
      (Real.exp a * Real.exp (a * Real.sqrt n)) *
      (4/a * Real.exp a)^k * (k.factorial : ℝ) := by
  have hk : Real.sqrt (n+k+1) ≤ Real.sqrt n + (k+1) := by
    rw [add_assoc]
    refine (sqrt_add_bound (by positivity) (by positivity)).trans
      (add_le_add le_rfl (Real.sqrt_le_self_iff.mpr (Or.inr ?_)))
    simp
  have hp := Real.pow_div_factorial_le_exp (a * Real.sqrt (n+k+1)) (by positivity) k
  have he : Real.exp (a * Real.sqrt (n+k+1)) ≤
      Real.exp a * Real.exp (a * Real.sqrt n) * Real.exp a ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [div_le_iff₀ (by positivity)] at hp
  calc
    _ = (4/a)^k * (a * Real.sqrt (n+k+1))^k := by
      rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    _ ≤ (4/a)^k * (Real.exp a * Real.exp (a * Real.sqrt n) * Real.exp a ^ k *
        (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right he (by positivity)))
        (by positivity)
    _ = _ := by rw [mul_pow (4/a)]; ring

end QG.Oscillator
