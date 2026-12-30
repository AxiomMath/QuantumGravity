import QG.Scalar.BlackHoles.Microscopic.Residence.ContactReflection

/-! A real finite frame places a symmetric reciprocal block on the
physical outgoing axes while fixing their orthogonal complement. -/

noncomputable section

open scoped Classical Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Extend the contact from the embedded finite frame by the identity
on its orthogonal complement. -/
def embedPartnerBlock (E : Matrix κ ι ℂ) (M : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  E * M * Eᴴ + (1 - E * Eᴴ)

theorem embedPartnerBlock_apply (E : Matrix κ ι ℂ) (M : Matrix ι ι ℂ) (hE : Eᴴ * E = 1) :
    embedPartnerBlock E M * E = E * M := by
  rw [embedPartnerBlock, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc (E * M) Eᴴ E, Matrix.mul_assoc E Eᴴ E, hE, Matrix.mul_one, Matrix.mul_one,
    sub_self, add_zero]

theorem embedPartnerBlock_unitary (E : Matrix κ ι ℂ) (M : Matrix ι ι ℂ)
    (hE : Eᴴ * E = 1) (hM : M ∈ Matrix.unitaryGroup ι ℂ) :
    embedPartnerBlock E M ∈ Matrix.unitaryGroup κ ℂ := by
  let A := E * M * Eᴴ
  let P := E * Eᴴ
  have hP : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hh : P * P = P := by
    dsimp only [P]
    rw [Matrix.mul_assoc E Eᴴ (E * Eᴴ), ← Matrix.mul_assoc Eᴴ E Eᴴ, hE, Matrix.one_mul]
  have hm : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  have hA : Aᴴ = E * Mᴴ * Eᴴ := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hleft : P * A = A := by
    dsimp only [P, A]
    rw [Matrix.mul_assoc E Eᴴ _, ← Matrix.mul_assoc Eᴴ (E * M) _, ← Matrix.mul_assoc Eᴴ E M, hE,
      Matrix.one_mul, ← Matrix.mul_assoc]
  have hright : Aᴴ * P = Aᴴ := by
    rw [hA]
    dsimp only [P]
    rw [Matrix.mul_assoc (E * Mᴴ) Eᴴ _, ← Matrix.mul_assoc Eᴴ E Eᴴ, hE, Matrix.one_mul]
  have hs : Aᴴ * A = P := by
    rw [hA]
    dsimp only [A, P]
    rw [Matrix.mul_assoc (E * Mᴴ) Eᴴ _, ← Matrix.mul_assoc Eᴴ (E * M) _,
      ← Matrix.mul_assoc Eᴴ E M, hE, Matrix.one_mul, ← Matrix.mul_assoc (E * Mᴴ) M Eᴴ,
      Matrix.mul_assoc E Mᴴ M, hm, Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff']
  change (A + (1-P))ᴴ * (A + (1-P)) = 1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hleft, hright, hh, hs]
  abel

omit [Fintype κ] [DecidableEq ι] in
theorem embedPartnerBlock_symmetric (E : Matrix κ ι ℂ) (M : Matrix ι ι ℂ)
    (hE : ∀ i j, conj (E i j) = E i j) (hM : Mᵀ = M) :
    (embedPartnerBlock E M)ᵀ = embedPartnerBlock E M := by
  have he : Eᴴ = Eᵀ := by
    ext i j
    exact hE j i
  rw [embedPartnerBlock, he, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
    Matrix.mul_assoc]

end QG.Scalar.Microscopic
