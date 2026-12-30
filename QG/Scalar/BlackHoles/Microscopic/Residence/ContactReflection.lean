import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup

/-! A reciprocal completion of a finite vacuum contact with disjoint
outgoing columns. The normalized real columns are completed by a
reflection in the span of their differences from the vacuum columns. -/

noncomputable section

open scoped Classical Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def stack {ν : Type*} (A : Matrix ι ν ℂ) (B : Matrix κ ν ℂ) :
    Matrix (ι ⊕ κ) ν ℂ := fun i j => i.elim (fun i => A i j) (fun i => B i j)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem stack_gram {ν : Type*} (A C : Matrix ι ν ℂ) (B D : Matrix κ ν ℂ) :
    (stack A B)ᵀ * stack C D = Aᵀ * C + Bᵀ * D := by
  ext i j
  simp [stack, Matrix.mul_apply, Fintype.sum_sum_type]

private def vacuumColumn (c : ι → ℝ) (A : Matrix κ ι ℂ) : Matrix (ι ⊕ κ) ι ℂ :=
  stack (Matrix.diagonal fun i => (c i : ℂ)) A

private def vacuumInclusion : Matrix (ι ⊕ κ) ι ℂ := stack 1 0

private def difference (c : ι → ℝ) (A : Matrix κ ι ℂ) : Matrix (ι ⊕ κ) ι ℂ :=
  vacuumInclusion - vacuumColumn c A

private def reciprocalWeight (c : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (1 - (c i : ℂ))⁻¹

omit [DecidableEq κ] in
private theorem vacuum_gram {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ) ^ 2) :
    (difference c A)ᵀ * difference c A =
      Matrix.diagonal fun i => 2 * (1 - (c i : ℂ)) := by
  have hD : difference c A =
      stack (Matrix.diagonal fun i => 1 - (c i : ℂ)) (-A) := by
    ext (i | i) j
    · simp [difference, vacuumInclusion, vacuumColumn, Matrix.one_apply, Matrix.diagonal_apply, stack]
      split <;> simp_all
    · simp [difference, vacuumInclusion, vacuumColumn, stack]
  rw [hD, stack_gram]
  simp only [Matrix.diagonal_transpose, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hA,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]

omit [DecidableEq κ] in
private theorem difference_transpose_inclusion (c : ι → ℝ) (A : Matrix κ ι ℂ) :
    (difference c A)ᵀ * vacuumInclusion =
      Matrix.diagonal fun i => 1 - (c i : ℂ) := by
  rw [difference, Matrix.transpose_sub, Matrix.sub_mul]
  simp [vacuumInclusion, vacuumColumn, stack_gram,
    ← Matrix.diagonal_one, ← Matrix.diagonal_sub]

/-- The real reciprocal completion, allowing an arbitrary number of
outgoing rows and allowing unit residual weight on any vacuum axis. -/
def reciprocalContact (c : ι → ℝ) (A : Matrix κ ι ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  1 - difference c A * reciprocalWeight c * (difference c A)ᵀ

omit [Fintype κ] in
theorem reciprocalContact_symmetric (c : ι → ℝ) (A : Matrix κ ι ℂ) :
    (reciprocalContact c A)ᵀ = reciprocalContact c A := by
  simp [reciprocalContact, reciprocalWeight, Matrix.transpose_mul, Matrix.mul_assoc]

theorem reciprocalContact_unitary {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hreal : ∀ i j, conj (A i j) = A i j)
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ) ^ 2) :
    reciprocalContact c A ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ := by
  let W := difference c A
  let D := reciprocalWeight c
  let E := W * D * Wᵀ
  have hd : D * (Wᵀ * W) * D = 2 • D := by
    change reciprocalWeight c * ((difference c A)ᵀ * difference c A) *
      reciprocalWeight c = _
    rw [vacuum_gram hA]
    dsimp only [D]
    simp only [reciprocalWeight, Matrix.diagonal_mul_diagonal, two_nsmul]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      by_cases he : 1 - (c i : ℂ) = 0
      · simp [he]
      · field_simp
        ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have he : E * E = 2 • E := by
    change W * D * Wᵀ * (W * D * Wᵀ) = 2 • (W * D * Wᵀ)
    calc
      _ = W * (D * (Wᵀ * W) * D) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hd, two_nsmul, Matrix.mul_add, Matrix.add_mul, two_nsmul]
  have hs : (reciprocalContact c A)ᴴ = reciprocalContact c A := by
    ext i j
    change conj (reciprocalContact c A j i) = reciprocalContact c A i j
    calc
      _ = reciprocalContact c A j i := ?_
      _ = _ := congrArg (fun M => M i j) (reciprocalContact_symmetric c A)
    have hone (i j : ι ⊕ κ) : conj ((1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) i j) = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hw (i : ι ⊕ κ) (j : ι) : conj (difference c A i j) = difference c A i j := by
      cases i with
      | inl i => by_cases h : i = j <;> simp [difference, stack, vacuumInclusion,
                    vacuumColumn, Matrix.one_apply, Matrix.diagonal_apply, h]
      | inr i => simp [difference, vacuumInclusion, vacuumColumn, stack, hreal]
    have hd (i j : ι) : conj (reciprocalWeight c i j) = reciprocalWeight c i j := by
      by_cases h : i = j <;> simp [reciprocalWeight, h]
    simp only [reciprocalContact, Matrix.sub_apply, map_sub, Matrix.mul_apply,
      map_sum, map_mul, Matrix.transpose_apply, hone, hw, hd]
  rw [Matrix.mem_unitaryGroup_iff']
  change (reciprocalContact c A)ᴴ * reciprocalContact c A = 1
  rw [hs]
  change (1 - E) * (1 - E) = 1
  simp only [sub_mul, mul_sub, one_mul, mul_one, he, two_nsmul]
  abel

theorem reciprocalContact_vacuum {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0) :
    reciprocalContact c A * vacuumInclusion = vacuumColumn c A := by
  rw [reciprocalContact, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ _ vacuumInclusion,
    difference_transpose_inclusion]
  have hd : difference c A * reciprocalWeight c *
        Matrix.diagonal (fun i => 1 - (c i : ℂ)) = difference c A := by
    rw [Matrix.mul_assoc]
    ext k i
    simp only [reciprocalWeight, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal]
    by_cases hi : 1 - (c i : ℂ) = 0
    · have hc : c i = 1 := by exact_mod_cast (sub_eq_zero.mp hi).symm
      rcases k with k | k
      · by_cases hk : k = i <;> simp [hc, hk, difference, vacuumInclusion, vacuumColumn,
          stack, Matrix.one_apply, Matrix.diagonal_apply]
      · simp [hi, difference, vacuumInclusion, vacuumColumn, stack, hzero i hc]
    · simp [hi]
  rw [hd, difference]
  abel

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem stack_mul_right {ν μ : Type*} [Fintype ν]
    (A : Matrix ι ν ℂ) (B : Matrix κ ν ℂ) (U : Matrix ν μ ℂ) :
    stack A B * U = stack (A * U) (B * U) := by
  ext (i | i) j <;> rfl

omit [DecidableEq ι] [DecidableEq κ] in
private theorem blockDiagonal_mul_stack {ν : Type*}
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (A : Matrix ι ν ℂ) (B : Matrix κ ν ℂ) :
    Matrix.fromBlocks U 0 0 V * stack A B = stack (U * A) (V * B) := by
  ext (i | i) j <;> simp [stack, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq κ] in
private theorem vacuumInclusion_read (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (i : ι ⊕ κ) (j : ι) :
    (S * (vacuumInclusion : Matrix (ι ⊕ κ) ι ℂ)) i j = S i (.inl j) := by
  simp [vacuumInclusion, stack, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private theorem blockDiagonal_unitary {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    Matrix.fromBlocks U 0 0 V ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  have hu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hv : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  simp [hu, hv, Matrix.fromBlocks_one]

/-- Complete by congruence with the single right mixer and the fixed
outgoing frame. Only the vacuum amplitude changes its output frame. -/
def mixedReciprocalContact (c : ι → ℝ) (A : Matrix κ ι ℂ)
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  let W := Matrix.fromBlocks U 0 0 V
  Wᵀ * reciprocalContact c A * W

theorem mixedReciprocalContact_symmetric_unitary {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hreal : ∀ i j, conj (A i j) = A i j)
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ) ^ 2)
    {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    mixedReciprocalContact c A U V ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ ∧
      (mixedReciprocalContact c A U V)ᵀ = mixedReciprocalContact c A U V := by
  let W := Matrix.fromBlocks U 0 0 V
  have hw : W ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ := blockDiagonal_unitary hU hV
  refine ⟨mul_mem (mul_mem (Matrix.transpose_mem_unitaryGroup_iff.mpr hw)
    (reciprocalContact_unitary hreal hA)) hw, ?_⟩
  simp [mixedReciprocalContact, Matrix.transpose_mul, reciprocalContact_symmetric, Matrix.mul_assoc]

private theorem mixedReciprocalContact_vacuum_aux {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0) (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) :
    mixedReciprocalContact c A U V * vacuumInclusion =
      stack (Uᵀ * Matrix.diagonal (fun i => (c i : ℂ)) * U) (Vᵀ * A * U) := by
  let W := Matrix.fromBlocks U 0 0 V
  let E : Matrix (ι ⊕ κ) ι ℂ := vacuumInclusion
  have hW : W * E = E * U := by
    simp [W, E, vacuumInclusion, blockDiagonal_mul_stack, stack_mul_right]
  have hE : reciprocalContact c A * E = vacuumColumn c A := reciprocalContact_vacuum hzero
  calc
    _ = Wᵀ * ((reciprocalContact c A * E) * U) := by
      change Wᵀ * reciprocalContact c A * W * E = _
      rw [Matrix.mul_assoc _ W, hW]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hE, ← Matrix.mul_assoc]
      simp [W, vacuumColumn, Matrix.fromBlocks_transpose, blockDiagonal_mul_stack, stack_mul_right]

theorem mixedReciprocalContact_nonzero_read {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0) (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ)
    (i : κ) (j : ι) : mixedReciprocalContact c A U V (.inr i) (.inl j) = (Vᵀ * A * U) i j := by
  rw [← vacuumInclusion_read (mixedReciprocalContact c A U V) _ j,
    mixedReciprocalContact_vacuum_aux hzero]
  rfl

theorem mixedReciprocalContact_zero_read {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0) (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) :
    (mixedReciprocalContact c A U V).toBlocks₁₁ =
      Uᵀ * Matrix.diagonal (fun i => (c i : ℂ)) * U := by
  ext i j
  change mixedReciprocalContact c A U V (.inl i) (.inl j) = _
  rw [← vacuumInclusion_read (mixedReciprocalContact c A U V) _ j,
    mixedReciprocalContact_vacuum_aux hzero]
  rfl

theorem mixedReciprocalContact_zero_effect {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (V : Matrix κ κ ℂ) :
    (mixedReciprocalContact c A U V).toBlocks₁₁ᴴ * (mixedReciprocalContact c A U V).toBlocks₁₁ =
      Uᴴ * Matrix.diagonal (fun i => ((c i ^ 2 : ℝ) : ℂ)) * U := by
  let D := Matrix.diagonal (fun i => (c i : ℂ))
  have hD : Dᴴ = D := by simp [D, Matrix.diagonal_conjTranspose]
  have hT : (Uᵀ)ᴴ * Uᵀ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.transpose_mem_unitaryGroup_iff.mpr hU)
  rw [mixedReciprocalContact_zero_read hzero]
  change (Uᵀ * D * U)ᴴ * (Uᵀ * D * U) = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD]
  calc
    _ = Uᴴ * (D * ((Uᵀ)ᴴ * Uᵀ) * D) * U := by simp only [mul_assoc]
    _ = _ := by
      rw [hT, mul_one]
      simp [D, Matrix.diagonal_mul_diagonal, pow_two]

end QG.Scalar.Microscopic
