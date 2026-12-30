import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Group.Real

/-! Coordinate expansion and operator-norm bounds for the reading Taylor coefficients. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The factorial-normalized derivative evaluated on the indicated coordinate vectors. -/
def newtonReadCoefficient {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i : ℕ) (a : Fin i → Fin d) : ℝ :=
  iteratedFDeriv ℝ i f x (fun j => Pi.single (a j) 1) / (i.factorial : ℝ)

/-- Expand a diagonal Taylor term over all ordered tuples of coordinates. -/
theorem newton_read_components {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i : ℕ) (v : Fin d → ℝ) :
    iteratedFDeriv ℝ i f x (fun _ => v) / (i.factorial : ℝ) =
      ∑ a : Fin i → Fin d, newtonReadCoefficient f x i a * ∏ j, v (a j) := by
  let L := iteratedFDeriv ℝ i f x
  have hv : (∑ b : Fin d, v b • (Pi.single b 1 : Fin d → ℝ)) = v := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hExpanded : L (fun _ => v) =
      ∑ a : Fin i → Fin d, L (fun j => v (a j) • Pi.single (a j) 1) := calc
    _ = L (fun _ => ∑ b : Fin d, v b • Pi.single b 1) := by rw [hv]
    _ = _ := L.map_sum (fun (_ : Fin i) (b : Fin d) => v b • (Pi.single b 1 : Fin d → ℝ))
  change L (fun _ => v) / (i.factorial : ℝ) = _
  rw [hExpanded, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [L.map_smul_univ]
  simp only [newtonReadCoefficient, smul_eq_mul, div_eq_mul_inv, L]
  ac_rfl

/-- Each coordinate coefficient is bounded by the derivative's operator norm. -/
theorem abs_newtonReadCoefficient_le {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i : ℕ) (a : Fin i → Fin d) :
    |newtonReadCoefficient f x i a| ≤ ‖iteratedFDeriv ℝ i f x‖ := by
  have hFactorial : (1 : ℝ) ≤ i.factorial := by
    exact_mod_cast Nat.one_le_of_lt i.factorial_pos
  rw [newtonReadCoefficient, abs_div,
    abs_of_nonneg (Nat.cast_nonneg i.factorial : 0 ≤ (i.factorial : ℝ))]
  apply (div_le_self (abs_nonneg _) hFactorial).trans
  rw [← Real.norm_eq_abs]
  simpa [Pi.norm_single] using
    (iteratedFDeriv ℝ i f x).le_opNorm (fun j => Pi.single (a j) 1)

end QG.Scalar.Fields
