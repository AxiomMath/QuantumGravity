import QG.Spectral.Sparse

/-! The finite Schur bound for a series of sparse matrices. -/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace QG.Spectral

/-- Entrywise summation preserves a finite Schur bound when the individual
bounds are summable. The row and column restrictions are arbitrary. -/
theorem finiteSeriesBound {ι : Type} (T : ι → ι → ℂ) (E : ℕ → ι → ι → ℂ)
    (N : ℕ → ℕ) (C : ℕ → ℝ) (a : ι → ℝ)
    (hseries : ∀ i j, HasSum (fun k => E k i j) (T i j))
    (hsparse : ∀ k, SparseMatrix (E k) (N k)) (hC : ∀ k, 0 ≤ C k)
    (hentry : ∀ k i j, ‖E k i j‖ ≤ C k * |a j|)
    (hbound : Summable (fun k => (N k : ℝ) * C k)) (s t : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ t, ‖∑ j ∈ s, T i j * f j‖ ^ 2) ≤
      (∑' k, (N k : ℝ) * C k) ^ 2 * ∑ j ∈ s, ‖(a j : ℂ) * f j‖ ^ 2 := by
  classical
  let vec (B : ι → ι → ℂ) : EuclideanSpace ℂ t :=
    WithLp.toLp 2 fun i : t => ∑ j ∈ s, B i j * f j
  have hrows : HasSum (fun k (i : t) => ∑ j ∈ s, E k i j * f j)
      (fun i : t => ∑ j ∈ s, T i j * f j) := by
    apply Pi.hasSum.mpr
    intro i
    change Tendsto (fun r : Finset ℕ => ∑ k ∈ r, ∑ j ∈ s, E k i j * f j) atTop
      (𝓝 (∑ j ∈ s, T i j * f j))
    have hl := tendsto_finsetSum s (fun j _ => (hseries i j).mul_right (f j))
    exact hl.congr fun r => Finset.sum_comm
  have hvec : HasSum (fun k => vec (E k)) (vec T) :=
    hrows.mapL (PiLp.continuousLinearEquiv 2 ℂ (fun _ : t => ℂ)).symm.toContinuousLinearMap
  let W := Real.sqrt (∑ j ∈ s, ‖(a j : ℂ) * f j‖ ^ 2)
  have hW : W ^ 2 = ∑ j ∈ s, ‖(a j : ℂ) * f j‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnorm (B : ι → ι → ℂ) : ‖vec B‖ ^ 2 = ∑ i ∈ t, ‖∑ j ∈ s, B i j * f j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_finset_coe (s := t) (fun i => ‖∑ j ∈ s, B i j * f j‖ ^ 2)
  have hpieces (k : ℕ) : ‖vec (E k)‖ ≤ ((N k : ℝ) * C k) * W := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC k))
      (Real.sqrt_nonneg _))).mp
    rw [hnorm, mul_pow, hW]
    simpa only [Complex.ofReal_one, abs_one, one_mul] using
      finiteSparseUpper (E k) (N k) (hsparse k).col (hsparse k).row (fun _ => 1) a (C k)
        (fun i j _ => by simpa only [abs_one, one_mul] using hentry k i j) s t f
  have hb := hvec.norm_le_of_bounded (hbound.hasSum.mul_right W) hpieces
  have hf := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rwa [hnorm, mul_pow, hW] at hf

end QG.Spectral
