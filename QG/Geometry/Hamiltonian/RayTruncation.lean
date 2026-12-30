import QG.Geometry.Hamiltonian.PotentialCoeff

/-! Finite Taylor truncations of a Banach-valued ray. -/

noncomputable section

namespace QG.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial consisting of the coefficients of orders strictly below `j`. -/
def truncateRay (j : ℕ) (A : ℝ → E) (t : ℝ) : E :=
  ∑ i ∈ Finset.range j, t ^ i • banachCoeff i A

theorem truncateRay_analytic (j : ℕ) (A : ℝ → E) :
    AnalyticAt ℝ (truncateRay j A) 0 := by
  exact Finset.analyticAt_fun_sum _ fun i _ => by fun_prop

theorem truncateRay_zero (j : ℕ) {A : ℝ → E} (h : A 0 = 0) :
    truncateRay j A 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  cases i <;> simp [banachCoeff, h]

theorem truncateRay_coeff (A : ℝ → E) {i j : ℕ} (hi : i < j) :
    banachCoeff i (truncateRay j A) = banachCoeff i A := by
  have hpow (k : ℕ) : ContDiffAt ℝ i (fun t : ℝ => t ^ k) 0 := by fun_prop
  have hmono (k : ℕ) : iteratedDeriv i (fun t : ℝ => t ^ k • banachCoeff k A) 0 =
      (if i = k then (k.factorial : ℝ) else 0) • banachCoeff k A := by
    rw [iteratedDeriv_smul_const (hpow k), iteratedDeriv_fun_pow_zero]
    by_cases hk : i = k <;> simp [hk]
  change (i.factorial : ℝ)⁻¹ • iteratedDeriv i (fun t : ℝ =>
    ∑ k ∈ Finset.range j, t ^ k • banachCoeff k A) 0 = banachCoeff i A
  rw [iteratedDeriv_fun_sum (I := Finset.range j)
    (f := fun k (t : ℝ) => t ^ k • banachCoeff k A) (fun k _ => (hpow k).smul contDiffAt_const)]
  simp only [hmono]
  rw [Finset.sum_eq_single i]
  · have hfac : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    rw [ite_eq_left rfl, smul_smul, inv_mul_cancel₀ hfac, one_smul]
  · intro k _ hki
    simp [Ne.symm hki]
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim

end QG.Geometry
