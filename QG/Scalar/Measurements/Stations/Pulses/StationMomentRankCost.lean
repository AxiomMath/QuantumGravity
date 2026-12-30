import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

open scoped BigOperators Classical InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {α β : Type} [Fintype α] [Fintype β]

open scoped Matrix.Norms.Frobenius in
def stationHilbertSchmidt (M : Matrix α β ℝ) : ℝ := ‖M‖

open scoped Matrix.Norms.Frobenius in
private theorem stationHilbertSchmidt_eq_sqrt (M : Matrix α β ℝ) :
    stationHilbertSchmidt M = Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) := by
  simp only [stationHilbertSchmidt, Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]

private theorem stationMomentRankCost_range (M : Matrix α β ℝ) :
    M.rank = Module.finrank ℝ (LinearMap.range M.toEuclideanLin) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact M.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun α ℝ).toBasis
    (EuclideanSpace.basisFun β ℝ).toBasis

open scoped Matrix.Norms.L2Operator

/-- Parseval on the range bounds the Hilbert–Schmidt norm by rank and operator norm. -/
theorem stationMomentRankCost (M : Matrix α β ℝ) :
    stationHilbertSchmidt M ≤ Real.sqrt (M.rank:ℝ) * ‖M‖ := by
  let L := M.toEuclideanLin.toContinuousLinearMap
  let S := LinearMap.range M.toEuclideanLin
  let b := stdOrthonormalBasis ℝ S
  let e := EuclideanSpace.basisFun β ℝ
  have hL : ‖L‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  have hrank : M.rank = Module.finrank ℝ S := stationMomentRankCost_range M
  have hcol (j : β) : ‖L (e j)‖ ^ 2 = ∑ i, ‖M i j‖ ^ 2 := by
    change ‖M.toEuclideanLin (EuclideanSpace.basisFun β ℝ j)‖ ^ 2 = _
    rw [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    change ‖(WithLp.toLp 2 (M *ᵥ Pi.single j (1:ℝ)) : EuclideanSpace ℝ α)‖ ^ 2 = _
    rw [Matrix.mulVec_single_one, PiLp.norm_sq_eq_of_L2]
    rfl
  have hparseval (j : β) : ‖L (e j)‖ ^ 2 =
      ∑ i, ‖⟪(b i : EuclideanSpace ℝ α), L (e j)⟫_ℝ‖ ^ 2 := by
    let y : S := M.toEuclideanLin.rangeRestrict (e j)
    exact (b.sum_sq_norm_inner_right y).symm
  have hadjointSum : (∑ i, ∑ j, ‖M i j‖ ^ 2) =
      ∑ k, ‖L.adjoint (b k : EuclideanSpace ℝ α)‖ ^ 2 := by
    calc
      _ = ∑ j, ‖L (e j)‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (hcol j).symm
      _ = ∑ j, ∑ k, ‖⟪(b k : EuclideanSpace ℝ α), L (e j)⟫_ℝ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => hparseval j
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [← L.adjoint_inner_left]
        exact e.sum_sq_norm_inner_left _
  have hsquares : (∑ k, ‖L.adjoint (b k : EuclideanSpace ℝ α)‖ ^ 2) ≤ (M.rank:ℝ) * ‖M‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin (Module.finrank ℝ S), ‖M‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 ?_
        have hb : ‖(b k : EuclideanSpace ℝ α)‖ = 1 := b.norm_eq_one k
        simpa only [ContinuousLinearMap.adjoint.norm_map, hb, mul_one, hL] using
          L.adjoint.le_opNorm (b k : EuclideanSpace ℝ α)
      _ = _ := by simp [nsmul_eq_mul, ← hrank]
  calc
    _ = Real.sqrt (∑ k, ‖L.adjoint (b k : EuclideanSpace ℝ α)‖ ^ 2) := by
      rw [stationHilbertSchmidt_eq_sqrt, hadjointSum]
    _ ≤ Real.sqrt ((M.rank:ℝ) * ‖M‖ ^ 2) := Real.sqrt_le_sqrt hsquares
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The trace can be computed on the range alone, with each diagonal entry bounded by the norm. -/
theorem stationMomentTraceCost (M : Matrix α α ℝ) :
    |M.trace| ≤ (M.rank:ℝ) * ‖M‖ := by
  let L := M.toEuclideanLin
  let A := L.toContinuousLinearMap
  let S := LinearMap.range L
  let b := stdOrthonormalBasis ℝ S
  let T := L.rangeRestrict.comp S.subtype
  have hA : ‖A‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  have hrank : M.rank = Module.finrank ℝ S := stationMomentRankCost_range M
  have hL : LinearMap.trace ℝ (EuclideanSpace ℝ α) L = M.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun α ℝ).toBasis]
    change (LinearMap.toMatrix _ _ M.toEuclideanLin).trace = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have htrace : M.trace = ∑ i, ⟪(b i : EuclideanSpace ℝ α), A (b i : EuclideanSpace ℝ α)⟫_ℝ := by
    calc
      _ = LinearMap.trace ℝ (EuclideanSpace ℝ α) L := hL.symm
      _ = LinearMap.trace ℝ (EuclideanSpace ℝ α) (S.subtype.comp L.rangeRestrict) :=
        congrArg (LinearMap.trace ℝ (EuclideanSpace ℝ α)) L.subtype_comp_rangeRestrict.symm
      _ = LinearMap.trace ℝ S T := LinearMap.trace_comp_comm' L.rangeRestrict S.subtype
      _ = _ := LinearMap.trace_eq_sum_inner T b
  rw [htrace, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ i, ‖⟪(b i : EuclideanSpace ℝ α), A (b i : EuclideanSpace ℝ α)⟫_ℝ‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℝ S), ‖M‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hb : ‖(b i : EuclideanSpace ℝ α)‖ = 1 := b.norm_eq_one i
      have hop := A.le_opNorm (b i : EuclideanSpace ℝ α)
      rw [hb, mul_one, hA] at hop
      refine (norm_inner_le_norm _ _).trans ?_
      rwa [hb, one_mul]
    _ = _ := by simp [nsmul_eq_mul, ← hrank]

end QG.Scalar.Measurements.Stations
