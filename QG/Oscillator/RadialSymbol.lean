import QG.Oscillator.Modes
import QG.Oscillator.Decay

/-! High-order single-mode symbols, with coefficient bounds on a complex disk. -/
noncomputable section
namespace QG.Oscillator
open Polynomial

/-- This controls every evaluation on the complex disk of radius S. -/
def diskSum (S : ℝ) (p : Polynomial ℝ) : ℝ :=
  ∑ k ∈ p.support, |p.coeff k| * S^k

def radialSeries (l : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ s, c k • X ^ (l+k)

theorem radialSeries_dvd (l : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) :
    (X : Polynomial ℝ)^l ∣ radialSeries l s c := by
  refine Finset.dvd_sum (fun k _ => ?_)
  rw [pow_add, ← mul_smul_comm]
  exact dvd_mul_right _ _

theorem modeValue_radialSeries (l : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) (m : ℕ) :
    modeValue (radialSeries l s c) m = ∑ k ∈ s, c k * modeEigen (l+k) m := by
  induction s using Finset.induction_on with
  | empty => simp [radialSeries,modeValue]
  | @insert k s hk ih =>
    rw [radialSeries, Finset.sum_insert hk, modeValue_add, modeValue_smul, modeValue_X_pow,
      Finset.sum_insert hk, ← ih]
    rfl

theorem diskSum_radialSeries (S : ℝ) (l : ℕ) (s : Finset ℕ) (c : ℕ → ℝ) :
    diskSum S (radialSeries l s c) = ∑ k ∈ s, |c k| * S^(l+k) := by
  have ha (j : ℕ) : (radialSeries l s c).coeff j =
      ∑ k ∈ s, if j = l+k then c k else 0 := by
    rw [radialSeries,finsetSum_coeff]
    simp [coeff_smul, coeff_X_pow]
  have hsub : (radialSeries l s c).support ⊆ s.image (l+·) := by
    intro j hj
    contrapose! hj
    rw [Polynomial.mem_support_iff,not_not,ha]
    exact Finset.sum_eq_zero fun k hk => ite_eq_right
      (fun he => hj (Finset.mem_image.mpr ⟨k,hk,he.symm⟩))
  rw [diskSum, Finset.sum_subset hsub (by
    intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj,abs_zero,zero_mul]),
    Finset.sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ha,Finset.sum_eq_single_of_mem k hk]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem modeSymbol_dvd {n : ℕ} (hbar : ℝ) (i : Fin n) {l : ℕ} {p : Polynomial ℝ}
    (h : X^l ∣ p) : modeRadius hbar i ^ l ∣ modeSymbol hbar i p := by
  obtain ⟨p,rfl⟩ := h
  rw [modeSymbol_eval, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  exact dvd_mul_right _ _

theorem modeSymbol_eval_le {n : ℕ} (hbar : ℝ) (i : Fin n) (p : Polynomial ℝ)
    (z : ScalarModel.Variable n → ℂ) {S : ℝ} (h : ‖MvPolynomial.eval z (modeRadius hbar i)‖ ≤ S) :
    ‖MvPolynomial.eval z (modeSymbol hbar i p)‖ ≤ diskSum S p := by
  simp only [modeSymbol, Polynomial.sum_def, MvPolynomial.smul_eq_C_mul, map_sum, map_mul,
    map_pow, MvPolynomial.eval_C]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (abs_nonneg _)

theorem modeRadius_eval_le {n : ℕ} {hbar : ℝ} (hh : 0 < hbar)
    {z : ScalarModel.Variable n → ℂ} {R : ℝ} (hz : ∀ v, ‖z v‖ ≤ R) (i : Fin n) :
    ‖MvPolynomial.eval z (modeRadius hbar i)‖ ≤ hbar⁻¹ * (R^2 + R^2) := by
  simp only [modeRadius, MvPolynomial.smul_eq_C_mul, map_mul, map_add, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (inv_nonneg.mpr hh.le)
  simp only [norm_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hz _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hz _) _)

end QG.Oscillator
