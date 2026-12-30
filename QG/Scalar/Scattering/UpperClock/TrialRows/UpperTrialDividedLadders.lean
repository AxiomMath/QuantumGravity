import QG.Scalar.Scattering.Collision.Generators.Core
import Mathlib.Data.Nat.Factorial.Basic

/-! The normalized Wick coefficient pays only for occupations in the
active annulus. Very soft spectator occupations are unrestricted. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

/-- Normalized scalar coefficient of the Wick term with p creation
legs and q annihilation legs and s remaining legs in the active annulus. -/
def trialDividedLadderFactor (r : ℝ) (p q s : ℕ) : ℝ :=
  Real.sqrt (((s+q).factorial : ℝ) * ((s+p).factorial : ℝ)) /
    ((s.factorial : ℝ) * r^(p+q))

private theorem factorial_ratio_desc (s k : ℕ) :
    ((s+k).factorial : ℝ) / (s.factorial : ℝ) = ((s+k).descFactorial k : ℝ) := by
  have hf : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  apply (div_eq_iff hf).mpr
  exact_mod_cast (show (s+k).factorial = (s+k).descFactorial k * s.factorial from by
    simpa only [Nat.add_sub_cancel, Nat.mul_comm] using
      (Nat.factorial_mul_descFactorial (n := s+k) (k := k) (by omega)).symm)

private theorem normalized_desc_le {r A : ℝ} (s k : ℕ)
    (hs : (s+k : ℝ) ≤ A*r^2) :
    ((s+k).descFactorial k : ℝ) ≤ A^k*(r^2)^k := by
  have h₁ : ((s+k).descFactorial k : ℝ) ≤ (s+k : ℝ)^k := by
    exact_mod_cast Nat.descFactorial_le_pow (s+k) k
  simpa only [mul_pow] using h₁.trans (pow_le_pow_left₀ (by positivity) hs k)

/-- For active count at most B*r² the squared ladder coefficient is
bounded independently of r and of all occupations outside the annulus. -/
theorem trialDividedLadderFactor_sq_le {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)
    (p q s : ℕ) (hs : (s : ℝ) ≤ B*r^2) :
    (trialDividedLadderFactor r p q s)^2 ≤ (B+(p : ℝ)+(q : ℝ))^(p+q) := by
  let A := B+(p : ℝ)+(q : ℝ)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 1 ≤ r^2 := by nlinarith
  have hb : (s+p : ℝ) ≤ A*r^2 := by
    have hp := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg p : 0 ≤ (p : ℝ))
    have hq : 0 ≤ (q : ℝ)*r^2 := by positivity
    dsimp [A]
    nlinarith
  have hc : (s+q : ℝ) ≤ A*r^2 := by
    have hq := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
    have hp : 0 ≤ (p : ℝ)*r^2 := by positivity
    dsimp [A]
    nlinarith
  have hh (k : ℕ) (hk : (s+k : ℝ) ≤ A*r^2) :=
    normalized_desc_le s k hk
  unfold trialDividedLadderFactor
  rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul]
  have hp : 0 < r^( (p+q)*2) := pow_pos hr' _
  have h₁ :
      (↑(s+q).factorial * ↑(s+p).factorial : ℝ) / (↑s.factorial ^ 2 * r^((p+q)*2)) =
      ((s+q).descFactorial q : ℝ) * ((s+p).descFactorial p : ℝ) / r^((p+q)*2) := by
    rw [← factorial_ratio_desc s p, ← factorial_ratio_desc s q]
    have hf : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
    field_simp
  rw [h₁]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ (A^q*(r^2)^q) * (A^p*(r^2)^p) :=
      mul_le_mul (hh q hc) (hh p hb) (by positivity) (by positivity)
    _ = A^(p+q)*r^((p+q)*2) := by
      have he (k : ℕ) : (r^2)^k = (r^k)^2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
      rw [he p, he q, pow_add A p q, pow_mul, pow_add r p q, mul_pow]
      ring

/-- An annular lower energy L/r gives the actual local count bound on
an energy cut. There is no constraint on the count in its complement. -/
theorem trialActiveCount_le {ι : Type*} [Fintype ι] (I : Finset ι)
    (energy : ι → ℝ) (hn : ∀ i, 0 ≤ energy i) {a r L : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hI : ∀ i ∈ I, L/r ≤ energy i)
    (hE : ∑ i, energy i ≤ 4*a*r) :
    (I.card : ℝ) ≤ (4*a/L)*r^2 := by
  have h₁ : (I.card : ℝ)*(L/r) ≤ ∑ i ∈ I, energy i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hI
  have h₂ : ∑ i ∈ I, energy i ≤ ∑ i, energy i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => hn i
  calc
    _ ≤ (4*a*r)/(L/r) := (le_div_iff₀ (div_pos hL hr)).mpr ((h₁.trans h₂).trans hE)
    _ = _ := by field_simp

end QG.Scalar.Scattering
