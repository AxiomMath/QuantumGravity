import QG.Scalar.Scattering.Products.OrderedPower
import QG.Scalar.Scattering.Collision.Occupation.DysonWeights

/-! Absolute summability of binomially weighted configuration powers. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

private theorem orderedPower_norm {H : Hilbert} (S : Sectors H) (k : ℕ) (u : realFrameSpace) :
    ‖orderedPower S k u‖ = ‖u‖^k / Real.sqrt (k.factorial : ℝ) := by
  have hSq : ‖orderedPower S k u‖^2 = (‖u‖^2)^k / (k.factorial : ℝ) := by
    have h := orderedPower_inner S k u u
    rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
    apply Complex.ofReal_injective
    push_cast at h ⊢
    exact h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hSq, div_pow, Real.sq_sqrt (Nat.cast_nonneg k.factorial),
    ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]

/-- The square-root binomial weights preserve absolute summability for each fixed shift. -/
theorem orderedPower_summable {H : Hilbert} (S : Sectors H) (r : ℕ) (u : realFrameSpace) :
    Summable (fun k : ℕ => Real.sqrt ((r+k).choose r) * ‖orderedPower S k u‖) := by
  have hChoose (k : ℕ) : Real.sqrt ((r+k).choose r) ≤ (2 : ℝ)^(r+k) := by
    have h : ((r+k).choose r : ℝ) ≤ (2 : ℝ)^(r+k) := by
      exact_mod_cast Nat.choose_le_two_pow (r+k) r
    exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_le_self_iff.mpr (Or.inr
      (one_le_pow₀ (by norm_num))))
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    ?_ ((summable_pow_div_sqrt_factorial (2 * ‖u‖) (by positivity)).mul_left ((2 : ℝ)^r))
  intro k
  rw [orderedPower_norm]
  calc
    _ ≤ (2 : ℝ)^(r+k) * (‖u‖^k / Real.sqrt (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (hChoose k) (by positivity)
    _ = _ := by
      rw [pow_add, mul_pow]
      ring

/-- Reindex a series starting in degree `s` by padding the earlier coefficients with zero. -/
theorem ordered_shift_sum {H : Hilbert} (s : ℕ) {y : ℕ → H.E} {u : H.E} (t : ℝ)
    (h : HasSum (fun k => (t : ℂ)^(s+k) • y k) u) :
    HasSum (fun n => (t : ℂ)^n • (if s ≤ n then y (n-s) else 0)) u := by
  let f (n : ℕ) := (t : ℂ)^n • (if s ≤ n then y (n-s) else 0)
  have hHead : ∑ n ∈ Finset.range s, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp only [f, ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hn)), smul_zero]
  have hTail : HasSum (fun k => f (k+s)) u := by
    refine h.congr_fun fun k => ?_
    simp only [f, show s ≤ k+s by omega, ite_true, Nat.add_sub_cancel, Nat.add_comm s k]
  simpa only [hHead, add_zero] using (hasSum_nat_add_iff (f := f) s).mp hTail

end QG.Scalar.Scattering
