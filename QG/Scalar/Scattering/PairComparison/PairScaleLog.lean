import QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound

/-! The angular logarithms are uniformly absorbed by half a power of the
invariant pair scale. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering

theorem sqrt_mul_one_add_log_two_div_pow_le {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (n : ℕ) :
    Real.sqrt t * (1 + Real.log (2 / t)) ^ n ≤
      2 ^ n * n.factorial * Real.sqrt (2 * Real.exp 1) := by
  let j := (1 + Real.log (2 / t)) / 2
  have hj : 0 ≤ j := by
    have hlog : 0 ≤ Real.log (2 / t) :=
      Real.log_nonneg ((one_le_div ht.1).2 (ht.2.trans (by norm_num)))
    dsimp only [j]
    linarith
  have hexp : Real.exp j ^ 2 = Real.exp 1 * (2 / t) := by
    rw [← Real.exp_nat_mul]
    have h' : (2 : ℝ) * j = 1 + Real.log (2 / t) := by dsimp [j]; ring
    rw [Nat.cast_ofNat, h', Real.exp_add, Real.exp_log (div_pos two_pos ht.1)]
  have hsq : Real.sqrt t * Real.exp j = Real.sqrt (2 * Real.exp 1) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt ht.1.le, hexp, Real.sq_sqrt (by positivity)]
    field_simp [ht.1.ne']
  have hp : j ^ n ≤ Real.exp j * n.factorial :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp j hj n)
  calc
    _ = 2^n * (Real.sqrt t * j^n) := by
      rw [← show (2 : ℝ) * j = 1 + Real.log (2 / t) by dsimp [j]; ring, mul_pow]
      ring
    _ ≤ 2^n * (Real.sqrt t * (Real.exp j * n.factorial)) := by gcongr
    _ = _ := by rw [← mul_assoc (Real.sqrt t), hsq]; ring

end QG.Scalar.Scattering
