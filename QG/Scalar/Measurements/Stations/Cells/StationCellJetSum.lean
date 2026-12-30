import QG.Scalar.Measurements.Stations.Cells.StationCellForce
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The transverse wave relation is linear at a fixed physical potential. -/

open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Joining finitely many transverse lists preserves the wave relation and
keeps each joined jet supported in the union of its constituent supports. -/
theorem stationCellJetSum {ι : Type} [Fintype ι] {d : ℕ} (V : ℕ → ℝ → ℝ)
    (F : ι → ℕ → ℝ → ℝ) (hF : ∀ i j, j ≤ d → ContDiff ℝ ∞ (F i j))
    (h : ∀ i j, j < d → ∀ x : ℝ, 2 * deriv (F i (j+1)) x + deriv (deriv (F i j)) x =
      stationCellForce V (F i) j x) :
    let G := fun j x => ∑ i, F i j x
    (∀ j ≤ d, ContDiff ℝ ∞ (G j) ∧ tsupport (G j) ⊆ ⋃ i, tsupport (F i j)) ∧
      ∀ j < d, ∀ x : ℝ, 2 * deriv (G (j+1)) x + deriv (deriv (G j)) x =
        stationCellForce V G j x := by
  intro G
  constructor
  · intro j hj
    refine ⟨ContDiff.sum (fun i _ => hF i j hj), ?_⟩
    refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
    by_contra hOutside
    apply hx
    exact Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (fun hi => hOutside (Set.mem_iUnion.mpr ⟨i, hi⟩))
  · have hDeriv (j : ℕ) (hj : j ≤ d) : deriv (G j) = fun x => ∑ i, deriv (F i j) x := by
      funext x
      exact deriv_fun_sum fun i _ => (hF i j hj).differentiable (by simp) x
    intro j hj x
    have hSecond : deriv (deriv (G j)) x = ∑ i, deriv (deriv (F i j)) x := by
      rw [hDeriv j hj.le]
      exact deriv_fun_sum fun i _ => ((hF i j hj.le).of_le (by simp)).differentiable_deriv_two x
    calc
      _ = ∑ i, (2 * deriv (F i (j+1)) x + deriv (deriv (F i j)) x) := by
        rw [hSecond, hDeriv (j+1) (Nat.succ_le_of_lt hj), Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i, stationCellForce V (F i) j x := Finset.sum_congr rfl fun i _ => h i j hj x
      _ = stationCellForce V G j x := by
        simp only [stationCellForce, G, Finset.mul_sum]
        exact Finset.sum_comm


end QG.Scalar.Measurements.Stations
