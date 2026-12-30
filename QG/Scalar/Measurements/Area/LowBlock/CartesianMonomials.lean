import QG.ScalarModel.Oscillators

/-! Cartesian monomials in the real Fourier convention. -/

noncomputable section

open Finset QG.ScalarModel
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Area.LowBlock

abbrev CartIndex (d : ℕ) := Axis → Fin (d+1)

def cartMonomial {d : ℕ} (a : CartIndex d) (x : Space3) : ℝ :=
  ∏ i, x i ^ (a i : ℕ)

def fourierMonomial {d : ℕ} (a : CartIndex d) (x : Space3) : ℂ :=
  (if Even (∑ i, (a i : ℕ)) then 1 else Complex.I) * (cartMonomial a x : ℂ)

theorem cartMonomial_continuous {d : ℕ} (a : CartIndex d) :
    Continuous (cartMonomial a) := by
  unfold cartMonomial
  exact continuous_finsetProd _ fun i _ =>
    (PiLp.continuous_apply (β := fun _ : Axis => ℝ) (p := 2) i).pow _

theorem fourierMonomial_continuous {d : ℕ} (a : CartIndex d) :
    Continuous (fourierMonomial a) := by
  unfold fourierMonomial
  exact continuous_const.mul (Complex.continuous_ofReal.comp (cartMonomial_continuous a))

theorem cartMonomial_neg {d : ℕ} (a : CartIndex d) (x : Space3) :
    cartMonomial a (-x) = (-1 : ℝ)^(∑ i, (a i : ℕ)) * cartMonomial a x := by
  simp only [cartMonomial, PiLp.neg_apply]
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => neg_pow (x i) (a i : ℕ))

theorem fourierMonomial_neg {d : ℕ} (a : CartIndex d) (x : Space3) :
    fourierMonomial a (-x) = conj (fourierMonomial a x) := by
  unfold fourierMonomial
  rw [cartMonomial_neg, neg_one_pow_eq_ite]
  split_ifs with h <;>
    simp [Complex.conj_ofReal, Complex.conj_I]

theorem fourierMonomial_norm {d : ℕ} (a : CartIndex d) (x : Space3) :
    ‖fourierMonomial a x‖ = |cartMonomial a x| := by
  unfold fourierMonomial
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  split_ifs <;> simp

theorem cartMonomial_abs_le {d : ℕ} (a : CartIndex d) {x : Space3} (hx : ‖x‖ ≤ 2) :
    |cartMonomial a x| ≤ (2 : ℝ)^(∑ i, (a i : ℕ)) := by
  rw [cartMonomial, abs_prod, ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hx) _)

theorem fourierMonomial_norm_le {d : ℕ} (a : CartIndex d) {x : Space3} (hx : ‖x‖ ≤ 2) :
    ‖fourierMonomial a x‖ ≤ (2 : ℝ)^(3*d) := by
  rw [fourierMonomial_norm]
  refine (cartMonomial_abs_le a hx).trans (pow_le_pow_right₀ (by norm_num) ?_)
  calc
    _ ≤ ∑ _i : Axis, d := sum_le_sum (fun i _ => Nat.le_of_lt_succ (a i).isLt)
    _ = _ := by simp [Axis]

end QG.Scalar.Measurements.Area.LowBlock
