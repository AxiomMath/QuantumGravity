import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The summable product majorant for a finite-dimensional cosine chart. -/

noncomputable section

namespace QG.Scalar.Fields

/-- The weight admits the constant mode and gives quadratic decay in
each independent cosine coordinate. -/
def relativeEntry_wickShellCosineWeight (n : ℕ) : ℝ := (((n+1 : ℕ) : ℝ)^2)⁻¹

private theorem wickShellCosineWeight_nonneg (n : ℕ) :
    0 ≤ relativeEntry_wickShellCosineWeight n := by
  unfold relativeEntry_wickShellCosineWeight
  positivity

private theorem wickShellCosineWeight_summable : Summable relativeEntry_wickShellCosineWeight :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ)))

/-- In a fixed number of coordinates, the product of the one-dimensional
cosine weights is summable, including when some frequencies are zero. -/
theorem relativeEntry_wickShellCosineProduct_summable (d : ℕ) :
    Summable (fun n : Fin d → ℕ => ∏ j, relativeEntry_wickShellCosineWeight (n j)) := by
  induction d with
  | zero =>
    classical
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    let g (n : Fin d → ℕ) : ℝ := ∏ j, relativeEntry_wickShellCosineWeight (n j)
    have hg : Summable g := ih
    have hProduct : 0 ≤ g := fun n =>
      Finset.prod_nonneg fun j _ => wickShellCosineWeight_nonneg (n j)
    have h : Summable (fun p : ℕ × (Fin d → ℕ) =>
        relativeEntry_wickShellCosineWeight p.1 * g p.2) :=
      wickShellCosineWeight_summable.mul_of_nonneg hg wickShellCosineWeight_nonneg hProduct
    have hEq (p : ℕ × (Fin d → ℕ)) :
        relativeEntry_wickShellCosineWeight p.1 * g p.2 =
          ∏ j, relativeEntry_wickShellCosineWeight (e p j) := by
      rw [Fin.prod_univ_succ]
      rfl
    exact e.summable_iff.mp (h.congr hEq)

/-- A uniform shell block price can be multiplied by the cosine
coefficient's product majorant. The assumption states exactly the
mixed-coordinate decay needed for absolute operator convergence. -/
theorem relativeEntry_wickShellCosineProduct_weighted {d : ℕ}
    (c : (Fin d → ℕ) → ℂ) (cost : (Fin d → ℕ) → ℝ) {M P : ℝ}
    (hM : 0 ≤ M)
    (hc : ∀ n, ‖c n‖ ≤ M * ∏ j, relativeEntry_wickShellCosineWeight (n j))
    (hCost : ∀ n, 0 ≤ cost n ∧ cost n ≤ P) :
    Summable (fun n => ‖c n‖ * cost n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (hCost n).1) ?_
    (((relativeEntry_wickShellCosineProduct_summable d).mul_left M).mul_right P)
  exact fun n => mul_le_mul (hc n) (hCost n).2 (hCost n).1
    (mul_nonneg hM (Finset.prod_nonneg fun _ _ => wickShellCosineWeight_nonneg _))

end QG.Scalar.Fields
