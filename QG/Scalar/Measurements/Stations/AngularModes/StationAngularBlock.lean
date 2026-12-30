import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Block
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularNormalize

/-! Normalization of the diagonal bands of a coercive angular Gram matrix. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Retain the entries whose two indices lie in the same band. -/
def stationBandDiagonal {ι κ : Type} [DecidableEq κ]
    (G : Matrix (ι × κ) (ι × κ) ℝ) : Matrix (ι × κ) (ι × κ) ℝ :=
  Matrix.of fun i j => if i.2 = j.2 then G i j else 0

/-- Convert a bound on squared coefficients to a Euclidean operator norm bound. -/
theorem stationAngularNorm {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (R : Matrix κ' κ' ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ a : κ' → ℝ, c * (∑ i, (R.mulVec a i)^2) ≤ ∑ i, (a i)^2) :
    ‖R‖ ≤ (Real.sqrt c)⁻¹ := by
  let T := Matrix.toEuclideanCLM (n := κ') (𝕜 := ℝ) R
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound T (inv_nonneg.mpr (Real.sqrt_nonneg c))
  intro x
  have hSq : c * ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa only [T, Matrix.ofLp_toEuclideanCLM] using h (WithLp.ofLp x)
  have hRoot : (‖T x‖ * Real.sqrt c)^2 ≤ ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le, mul_comm]
    exact hSq
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.sqrt_pos.2 hc)).2 (le_of_sq_le_sq hRoot (norm_nonneg _))

/-- Normalize each diagonal band by congruence with a common operator norm bound. -/
theorem stationAngularBlock {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (G : Matrix (ι × κ) (ι × κ) ℝ) (hG : Gᵀ = G)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ a : ι × κ → ℝ, c * (∑ i, (a i)^2) ≤ ∑ i, a i * G.mulVec a i) :
    ∃ R : Matrix (ι × κ) (ι × κ) ℝ, (∀ i j, i.2 ≠ j.2 → R i j = 0) ∧
      Rᵀ * stationBandDiagonal G * R = 1 ∧ ‖R‖ ≤ (Real.sqrt c)⁻¹ := by
  let B (k : κ) : Matrix ι ι ℝ := G.submatrix (fun i => (i, k)) (fun i => (i, k))
  have hSym (k : κ) : (B k)ᵀ = B k := by
    ext i j
    exact congrArg (fun A : Matrix (ι × κ) (ι × κ) ℝ => A (i, k) (j, k)) hG
  have hCoercive (k : κ) (a : ι → ℝ) :
      c * (∑ i, (a i)^2) ≤ ∑ i, a i * (B k).mulVec a i := by
    let a' : ι × κ → ℝ := fun q => if q.2 = k then a q.1 else 0
    have hAction (i : ι) : G.mulVec a' (i, k) = (B k).mulVec a i := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, a', B, mul_ite]
    have hCoeff : (∑ q, (a' q)^2) = ∑ i, (a i)^2 := by
      rw [Fintype.sum_prod_type]
      simp [a', apply_ite (fun x : ℝ => x^2)]
    have hForm : (∑ q, a' q * G.mulVec a' q) = ∑ i, a i * (B k).mulVec a i := by
      rw [Fintype.sum_prod_type]
      simp [a', ite_mul, hAction]
    simpa only [hCoeff, hForm] using h a'
  choose R hCongr hBound using fun k => stationAngularNormalize (B k) (hSym k) hc (hCoercive k)
  have hBand : stationBandDiagonal G = blockDiagonal B := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hkl : k = l
    · subst l
      simp [stationBandDiagonal, B]
    · simp [stationBandDiagonal, blockDiagonal_apply, hkl]
  refine ⟨blockDiagonal R, ?_, ?_, stationAngularNorm (blockDiagonal R) hc ?_⟩
  · intro i j hij
    simp [blockDiagonal_apply, hij]
  · calc
      (blockDiagonal R)ᵀ * stationBandDiagonal G * blockDiagonal R =
          blockDiagonal (fun k => (R k)ᵀ * B k * R k) := by
        rw [hBand, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul]
      _ = 1 := by
        simp only [hCongr]
        exact blockDiagonal_one
  · intro a
    have hAction (i : ι) (k : κ) :
        (blockDiagonal R).mulVec a (i, k) = (R k).mulVec (fun j => a (j, k)) i := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right (fun q => (a q)^2),
      Finset.mul_sum]
    simp only [hAction]
    exact Finset.sum_le_sum (fun k _ => hBound k (fun i => a (i, k)))

end QG.Scalar.Measurements.Stations
