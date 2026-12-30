import QG.ScalarModel.Processes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Operator-norm bounds for rectangular finite tensor products. -/

noncomputable section
open scoped Classical InnerProductSpace BigOperators
open QG.ScalarModel

set_option autoImplicit false

open WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

-- Reindexing and block replication use the Euclidean slice arguments from
-- PressureHardSpinJets. The matrices here may have different row and column types.
private theorem stationTensorReindex_norm_le {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    (e : ι ≃ α) (f : κ ≃ β) (A : Matrix ι κ ℂ) :
    ‖Matrix.reindex e f A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (Matrix.reindex e f A)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let u : EuclideanSpace ℂ κ := toLp 2 (fun j => x (f j))
  have hu : ‖u‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp only [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp f (fun j => ‖x j‖ ^ 2)
  let B := Matrix.reindex e f A
  change ‖toLp 2 (B *ᵥ ofLp x)‖ ≤ _
  have he (i : ι) : (B *ᵥ ofLp x) (e i) = (A *ᵥ ofLp u) i := by
    unfold Matrix.mulVec dotProduct
    rw [← Equiv.sum_comp f]
    simp [B, u, Matrix.reindex_apply]
  have hOut : ‖toLp 2 (B *ᵥ ofLp x)‖ = ‖toLp 2 (A *ᵥ ofLp u)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp e]
    simp only [he]
  rw [hOut, ← hu]
  exact A.l2_opNorm_mulVec u

private theorem stationTensorKronOne_norm_le {α β Λ : Type*} [Fintype α] [Fintype β] [Fintype Λ]
    [DecidableEq Λ] (A : Matrix α β ℂ) :
    ‖A ⊗ₖ (1 : Matrix Λ Λ ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (A ⊗ₖ (1 : Matrix Λ Λ ℂ))]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let slice (a : Λ) (j : β) : ℂ := x (j, a)
  let B : Matrix (α × Λ) (β × Λ) ℂ := A ⊗ₖ (1 : Matrix Λ Λ ℂ)
  have he (i : α) (a : Λ) : (B *ᵥ ofLp x) (i, a) = (A *ᵥ slice a) i := by
    simp [B, slice, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  change ‖toLp 2 (B *ᵥ ofLp x)‖ ≤ ‖A‖ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    _ = ∑ a, ‖toLp 2 (A *ᵥ slice a)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, he]
      exact Finset.sum_comm
    _ ≤ ∑ a, (‖A‖ * ‖toLp 2 (slice a)‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (toLp 2 (slice a))) _
    _ = (‖A‖ * ‖x‖) ^ 2 := by
      simp only [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice]
      rw [Finset.sum_comm]

private theorem stationTensorKron_norm_le {α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have hB : ‖(1 : Matrix β β ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
    rw [Matrix.one_kronecker, ← Matrix.kronecker_one]
    exact (stationTensorReindex_norm_le (Equiv.prodComm γ β) (Equiv.prodComm δ β)
      (B ⊗ₖ (1 : Matrix β β ℂ))).trans (stationTensorKronOne_norm_le B)
  have hFactor : A ⊗ₖ B =
      (A ⊗ₖ (1 : Matrix γ γ ℂ)) * ((1 : Matrix β β ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hFactor]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (stationTensorKronOne_norm_le A) hB (norm_nonneg _) (norm_nonneg _))

private theorem stationTensorProduct_norm_le {α : Type} [Fintype α] (s : ℕ)
    (β : Fin s → Type) [∀ j, Fintype (β j)] (M : ∀ j, Matrix (β j) α ℂ) :
    ‖Matrix.of (fun b a => ∏ j, M j (b j) (a j) : (∀ j, β j) → (Fin s → α) → ℂ)‖ ≤
      ∏ j, ‖M j‖ := by
  induction s with
  | zero =>
    let _ : DecidableEq Unit := Classical.decEq Unit
    let e : Unit ≃ (∀ j : Fin 0, β j) := Equiv.ofUnique _ _
    let f : Unit ≃ (Fin 0 → α) := Equiv.ofUnique _ _
    have h :
        Matrix.of (fun b a => ∏ j, M j (b j) (a j) : (∀ j, β j) → (Fin 0 → α) → ℂ) =
          Matrix.reindex e f (1 : Matrix Unit Unit ℂ) := by
      apply Matrix.ext
      intro b a
      rw [Matrix.of_apply, Fin.prod_univ_zero]
      change (1 : ℂ) = (1 : Matrix Unit Unit ℂ) (e.symm b) (f.symm a)
      rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim (e.symm b) (f.symm a))]
    rw [h, Fin.prod_univ_zero]
    exact (stationTensorReindex_norm_le e f (1 : Matrix Unit Unit ℂ)).trans (by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le)
  | succ s ih =>
    let B : Matrix (∀ j : Fin s, β j.succ) (Fin s → α) ℂ :=
      fun b a => ∏ j : Fin s, M j.succ (b j) (a j)
    let e := Fin.consEquiv β
    let f := Fin.consEquiv (fun _ : Fin (s+1) => α)
    have h :
        Matrix.of (fun b a => ∏ j, M j (b j) (a j) : (∀ j, β j) → (Fin (s+1) → α) → ℂ) =
          Matrix.reindex e f (M 0 ⊗ₖ B) := by
      apply Matrix.ext
      intro b a
      rw [Matrix.of_apply, Fin.prod_univ_succ]
      rfl
    rw [h, Fin.prod_univ_succ]
    have hTail : ‖B‖ ≤ ∏ j : Fin s, ‖M j.succ‖ :=
      ih (fun j : Fin s => β j.succ) (fun j : Fin s => M j.succ)
    exact (stationTensorReindex_norm_le e f _).trans
      ((stationTensorKron_norm_le _ _).trans (mul_le_mul_of_nonneg_left hTail (norm_nonneg _)))

private def stationTensorEntries {ι η : Type} [Fintype ι] [Fintype η]
    (T : Between (Register ι) (Register η)) : Matrix η ι ℂ :=
  fun b a => ⟪ket b,T (ket a)⟫_ℂ

private theorem stationTensorEntries_norm {ι η : Type} [Fintype ι] [Fintype η]
    (T : Between (Register ι) (Register η)) : ‖stationTensorEntries T‖ = ‖T‖ := by
  let a := EuclideanSpace.basisFun ι ℂ
  let b := EuclideanSpace.basisFun η ℂ
  have hEntries : stationTensorEntries T = LinearMap.toMatrix a.toBasis b.toBasis T.toLinearMap := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    change ⟪ket i,T (ket j)⟫_ℂ = b.repr (T (ket j)) i
    rw [OrthonormalBasis.repr_apply_apply]
    rfl
  rw [Matrix.l2_opNorm_def, hEntries, LinearEquiv.trans_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  rfl

/-- A factorized finite register map has operator norm at most the product of
the norms of its factors, with no square-matrix restriction. -/
theorem stationTensorNorm {s : ℕ} {α ι η : Type} [Fintype α] [Fintype ι] [Fintype η]
    {β : Fin s → Type} [∀ j, Fintype (β j)]
    (e : ι ≃ (Fin s → α)) (f : η ≃ (∀ j, β j))
    (A : ∀ j, Between (Register α) (Register (β j)))
    (T : Between (Register ι) (Register η))
    (h : ∀ a b, ⟪ket b,T (ket a)⟫_ℂ =
      ∏ j, ⟪ket (f b j),A j (ket (e a j))⟫_ℂ) :
    ‖T‖ ≤ ∏ j, ‖A j‖ := by
  let M (j : Fin s) := stationTensorEntries (A j)
  let P : Matrix (∀ j, β j) (Fin s → α) ℂ := fun b a => ∏ j, M j (b j) (a j)
  have hEntries : stationTensorEntries T = Matrix.reindex f.symm e.symm P := by
    apply Matrix.ext
    intro b a
    change ⟪ket b,T (ket a)⟫_ℂ = ∏ j, M j (f b j) (e a j)
    exact h a b
  calc
    ‖T‖ = ‖stationTensorEntries T‖ := (stationTensorEntries_norm T).symm
    _ = ‖Matrix.reindex f.symm e.symm P‖ := congrArg norm hEntries
    _ ≤ ‖P‖ := stationTensorReindex_norm_le f.symm e.symm P
    _ ≤ ∏ j, ‖M j‖ := stationTensorProduct_norm_le s β M
    _ = ∏ j, ‖A j‖ := by simp only [M, stationTensorEntries_norm]

end QG.Scalar.Measurements.Stations
