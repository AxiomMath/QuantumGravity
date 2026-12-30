import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Analyticity of the minors used for cell selection. -/

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A square minor of a matrix with analytic entries is analytic. -/
theorem stationCellDet {E ρ ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix ρ ι ℝ) {U : Set E}
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun p => A p i j) U)
    (d : ℕ) (r : Fin d → ρ) (c : Fin d → ι) :
    AnalyticOnNhd ℝ (fun p => ((A p).submatrix r c).det) U := by
  intro p hp
  simp_rw [Matrix.det_apply', Matrix.submatrix_apply]
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hA (r (σ i)) (c i) p hp)


end QG.Scalar.Measurements.Stations
