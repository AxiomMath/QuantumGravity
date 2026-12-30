import QG.Scalar.Laboratory.Newton.Densities.NewtonDiagonalJet
import Mathlib.Analysis.SpecificLimits.Normed

/-! Geometric coefficient bounds control all fixed-order derivatives of
finite diagonal sums. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For each fixed derivative order, one bound works on the whole radius
`r` ball for every series with the same coefficient bounds and every
finite selection of its coefficients. -/
theorem newton_series_jet_bound {C B r : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hBr : B*r < 1) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (p : FormalMultilinearSeries ℝ E F),
      (∀ n, ‖p n‖ ≤ C * B^n) → ∀ (s : Finset ℕ) (x : E), ‖x‖ ≤ r →
      ‖iteratedFDeriv ℝ k (fun y => ∑ n ∈ s, p n (fun _ => y)) x‖ ≤ M := by
  let ρ := max r (B⁻¹ / 2)
  have hρ : 0 < ρ := (half_pos (inv_pos.mpr hB)).trans_le (le_max_right _ _)
  have hrρ : r ≤ ρ := le_max_left _ _
  have hBρ : B*ρ < 1 := by
    dsimp only [ρ]
    rw [mul_max_of_nonneg _ _ hB.le, max_lt_iff]
    refine ⟨hBr, ?_⟩
    rw [← mul_div_assoc, mul_inv_cancel₀ hB.ne']
    norm_num
  let majorant (n : ℕ) := (C / ρ^k) * ((n : ℝ)^k * (B*ρ)^n)
  have hNonneg (n : ℕ) : 0 ≤ majorant n := by
    dsimp only [majorant]
    positivity
  have hSummable : Summable majorant := by
    have hnorm : ‖B*ρ‖ < 1 := by rwa [Real.norm_of_nonneg (mul_nonneg hB.le hρ.le)]
    exact (summable_pow_mul_geometric_of_norm_lt_one k hnorm).mul_left _
  have hSumNonneg : 0 ≤ ∑' n, majorant n := tsum_nonneg hNonneg
  refine ⟨1 + ∑' n, majorant n, by linarith, ?_⟩
  intro p hp s x hx
  have hTerm (n : ℕ) :
      ‖iteratedFDeriv ℝ k (fun y : E => p n (fun _ => y)) x‖ ≤ majorant n := by
    apply (newton_diagonal_jet_bound (p n) k x).trans
    by_cases hkn : k ≤ n
    · have hFactorial : (n.descFactorial k : ℝ) ≤ (n : ℝ)^k := by
        exact_mod_cast Nat.descFactorial_le_pow n k
      calc
        _ ≤ (n : ℝ)^k * (C * B^n) * ρ^(n-k) := by
          gcongr
          · exact hp n
          · exact hx.trans hrρ
        _ = majorant n := by
          dsimp only [majorant]
          rw [pow_sub₀ _ hρ.ne' hkn, mul_pow, div_eq_mul_inv]
          ring
    · rw [Nat.descFactorial_of_lt (lt_of_not_ge hkn), Nat.cast_zero, zero_mul, zero_mul]
      exact hNonneg n
  rw [iteratedFDeriv_fun_sum_apply
    (fun n _ => (newton_diagonal_contDiff (p n) k).contDiffAt)]
  calc
    _ ≤ ∑ n ∈ s, ‖iteratedFDeriv ℝ k (fun y : E => p n (fun _ => y)) x‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, majorant n := Finset.sum_le_sum fun n _ => hTerm n
    _ ≤ ∑' n, majorant n := hSummable.sum_le_tsum s fun n _ => hNonneg n
    _ ≤ _ := by linarith

end QG.Scalar.Laboratory
