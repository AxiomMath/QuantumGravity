import QG.Scalar.Laboratory.Controls.WorkingCorrection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Ring.Units

/-! Uniform norm control of the exact compact mixed-Gram correction. -/

noncomputable section

open QG.ScalarModel QG.Canonical.InstalledSupply
open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

variable {ι : Type} [Fintype ι]

/-- The exact Gram inverse is uniformly close to identity in the Euclidean
operator norm. The bound is independent of the number of axes. -/
theorem compactGram_inverse_bound (G : Matrix ι ι ℝ) (h : ‖G - 1‖ ≤ 1 / 2) :
    IsUnit G.det ∧ ‖G⁻¹ - 1‖ ≤ 2 * ‖G - 1‖ := by
  let E := (1 : Matrix ι ι ℝ) - G
  have he : ‖E‖ = ‖G - 1‖ := norm_sub_rev _ _
  have hE : ‖E‖ < 1 := by rw [he]; linarith
  have hG : IsUnit G := by
    rw [← show 1 - E = G by simp [E]]
    exact (Units.oneSub E hE).isUnit
  refine ⟨(Matrix.isUnit_iff_isUnit_det G).mp hG, ?_⟩
  have hInv : ‖G⁻¹‖ ≤ 2 := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← show 1 - E = G by simp [E],
      NormedRing.inverse_one_sub E hE]
    change ‖∑' i : ℕ, E ^ i‖ ≤ 2
    refine (tsum_geometric_le_of_norm_lt_one E hE).trans ?_
    have hOne : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have hGeom : (1 - ‖E‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (sub_pos.mpr hE) (by norm_num : (0 : ℝ) < 2), he]
      linarith
    linarith
  have hProd : G⁻¹ - 1 = G⁻¹ * E := by
    simp only [E, mul_sub, mul_one, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hG)]
  rw [hProd, ← he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))

/-- Once the supported quadratures have the two real-mate signs, the same
mixed-Gram correction gives an exact canonical frame and a uniform bound
on its change of coordinates. -/
theorem compactGram_correctFrame (q p : ι → Amp)
    (hq : ∀ i, Amplitude (q i)) (hp : ∀ i, Amplitude (p i))
    (hRealQ : ∀ i, realMate (q i) = (-1 : ℝ) • q i)
    (hRealP : ∀ i, realMate (p i) = p i)
    (hG : ‖workingGram q p - 1‖ ≤ 1 / 2) :
    Shift q (correctMomentum q p) ∧ sameSpan q (correctMomentum q p) q p ∧
      ‖(workingGram q p)⁻¹ - 1‖ ≤ 2 * ‖workingGram q p - 1‖ := by
  obtain ⟨hUnit, hNorm⟩ := compactGram_inverse_bound (workingGram q p) hG
  obtain ⟨hShift, hSpan⟩ := workingCorrection q p hq hp hRealQ hRealP hUnit
  exact ⟨hShift, hSpan, hNorm⟩

end QG.Scalar.Laboratory
