import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent
import Mathlib.Analysis.Matrix.Order

/-! Finite mixed occupation forms from positive one-leg Gram differences. -/

noncomputable section

open QG.ScalarModel QG.Recognition Matrix
open scoped ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Laboratory.Enlargement

variable {K : Hilbert} {hbar : ℝ} {ι : Type*}
set_option maxHeartbeats 1000000

/-- The Gram matrix of a family of product columns with the specified
untouched legs. This includes the all-ones Gram when the leg set is empty. -/
theorem posSemidef_entrywise_prod [Finite ι] {τ : Type*} (s : Finset τ)
    (G : τ → Matrix ι ι ℂ) (hG : ∀ j ∈ s, (G j).PosSemidef) :
    (Matrix.of fun i k => ∏ j ∈ s, G j i k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (Matrix.of fun i k : ι => ∏ j ∈ (∅ : Finset τ), G j i k) =
        Matrix.gram ℂ (fun _ : ι => (1 : ℂ)) := by
      ext i k
      simp [inner_self_eq_norm_sq_to_K]
    rw [he]
    exact Matrix.posSemidef_gram _ _
  | insert j s hj ih =>
    have he : (Matrix.of fun i k => ∏ l ∈ insert j s, G l i k) =
        G j ⊙ (Matrix.of fun i k => ∏ l ∈ s, G l i k) := by
      ext i k
      simp only [Matrix.of_apply,Finset.prod_insert hj,Matrix.hadamard_apply]
    rw [he]
    exact (hG j (Finset.mem_insert_self _ _)).hadamard
      (ih (fun l hl => hG l (Finset.mem_insert_of_mem hl)))

/-- Each form difference is inserted on a single occupied leg. Positivity
survives the product with all untouched Gram factors and the sum of the
single-leg differences, even when the legs have distinct label families. -/
theorem posSemidef_tensor_leg_sum [Finite ι] {τ : Type*} [DecidableEq τ] (s : Finset τ)
    (G D : τ → Matrix ι ι ℂ) (hG : ∀ j ∈ s, (G j).PosSemidef)
    (hD : ∀ j ∈ s, (D j).PosSemidef) :
    (∑ j ∈ s, D j ⊙ (Matrix.of fun i k => ∏ l ∈ s.erase j, G l i k)).PosSemidef := by
  classical
  apply Matrix.posSemidef_sum
  intro j hj
  exact (hD j hj).hadamard (posSemidef_entrywise_prod _ G
    (fun l hl => hG l (Finset.mem_of_mem_erase hl)))

private def gramEntryPower (a : ι → dialScreen) (n : ℕ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟪a i,a j⟫_ℂ ^ n

private theorem gramEntryPower_posSemidef [Finite ι] (a : ι → dialScreen) (n : ℕ) :
    (gramEntryPower a n).PosSemidef := by
  have h := posSemidef_entrywise_prod (ι := ι) (Finset.univ : Finset (Fin n))
    (fun _ => Matrix.gram ℂ a) (fun _ _ => Matrix.posSemidef_gram ℂ a)
  have he : (Matrix.of fun i j => ∏ _k ∈ (Finset.univ : Finset (Fin n)),
      (Matrix.gram ℂ a) i j) = gramEntryPower a n := by
    ext i j
    simp only [Matrix.of_apply, gramEntryPower, Matrix.gram_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rwa [he] at h

/-- The positive one-leg form summed over the occupied legs. The input
labels are the original screen vectors and the output labels are their
one-particle square-root form columns. The vacuum value is zero. -/
def coherentOccupationFormMatrix (n : ℕ) (a b : ι → dialScreen) : Matrix ι ι ℂ :=
  ((n : ℝ) / n.factorial) • (Matrix.gram ℂ b ⊙ gramEntryPower a (n-1))

/-- The real quadratic form of the sum of one-leg forms, on a finite
mixed coherent input with arbitrary complex coefficients. -/
def coherentOccupationForm [Fintype ι] (n : ℕ) (a b : ι → dialScreen) (c : ι → ℂ) : ℝ :=
  (star c ⬝ᵥ (coherentOccupationFormMatrix n a b *ᵥ c)).re

/-- Exact mixed matrix entries in the original occupation normalization. -/
theorem coherentOccupationFormMatrix_apply (n : ℕ) (a b : ι → dialScreen) (i j : ι) :
    coherentOccupationFormMatrix n a b i j =
      ((n : ℂ) / n.factorial) * (⟪b i,b j⟫_ℂ * ⟪a i,a j⟫_ℂ ^ (n-1)) := by
  simp [coherentOccupationFormMatrix,gramEntryPower,Complex.real_smul]

/-- The mixed entry is the occupation-normalized sum of the individual
insertions, with a separate Gram factor for every untouched leg. -/
theorem coherentOccupationFormMatrix_apply_sum (n : ℕ) (a b : ι → dialScreen) (i j : ι) :
    coherentOccupationFormMatrix n a b i j =
      (1 / (n.factorial : ℂ)) * ∑ m : Fin n,
        ⟪b i,b j⟫_ℂ * ∏ _l ∈ Finset.univ.erase m, ⟪a i,a j⟫_ℂ := by
  have hprod (m : Fin n) : (∏ _l ∈ Finset.univ.erase m, ⟪a i,a j⟫_ℂ) =
      ⟪a i,a j⟫_ℂ ^ (n-1) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin]
  simp only [coherentOccupationFormMatrix_apply, hprod, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Insertion of the identity on each leg is the number form on the
original physical occupation columns. -/
theorem coherentOccupationFormMatrix_number (F : Fock K hbar)
    (n : ℕ) (a : ι → dialScreen) :
    coherentOccupationFormMatrix n a a =
      (n : ℝ) • Matrix.gram ℂ (fun i => screenExpOccupation F n (a i)) := by
  cases n with
  | zero => simp [coherentOccupationFormMatrix]
  | succ n =>
    ext i j
    rw [coherentOccupationFormMatrix_apply,Matrix.smul_apply,Complex.real_smul,Matrix.gram_apply,
      screenExpOccupation_inner, Nat.succ_sub_one, pow_succ']
    push_cast
    ring

private def matrixReQuad [Fintype ι] (D : Matrix ι ι ℂ) (c : ι → ℂ) : ℝ :=
  (star c ⬝ᵥ (D *ᵥ c)).re

private theorem matrixReQuad_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] (a : ι → E) (c : ι → ℂ) :
    matrixReQuad (Matrix.gram ℂ a) c = ‖∑ i, c i • a i‖ ^ 2 := by
  rw [matrixReQuad,Matrix.star_dotProduct_gram_mulVec,norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private theorem matrixReQuad_add [Fintype ι] (D E : Matrix ι ι ℂ) (c : ι → ℂ) :
    matrixReQuad (D + E) c = matrixReQuad D c + matrixReQuad E c := by
  simp only [matrixReQuad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem matrixReQuad_sub [Fintype ι] (D E : Matrix ι ι ℂ) (c : ι → ℂ) :
    matrixReQuad (D - E) c = matrixReQuad D c - matrixReQuad E c := by
  simp only [matrixReQuad, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem matrixReQuad_smul [Fintype ι] (r : ℝ) (D : Matrix ι ι ℂ) (c : ι → ℂ) :
    matrixReQuad (r • D) c = r * matrixReQuad D c := by
  simp only [matrixReQuad, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

private theorem gram_difference_posSemidef [Fintype ι] (a b p : ι → dialScreen)
    (C R : ℝ) (h : ∀ d : ι → ℂ,
      ‖∑ i, d i • b i‖ ^ 2 ≤ C * (R * ‖∑ i, d i • a i‖ ^ 2 + ‖∑ i, d i • p i‖ ^ 2)) :
    (C • (R • Matrix.gram ℂ a + Matrix.gram ℂ p) - Matrix.gram ℂ b).PosSemidef := by
  have hHermitian : (C • (R • Matrix.gram ℂ a + Matrix.gram ℂ p) -
      Matrix.gram ℂ b).IsHermitian :=
    (((Matrix.isHermitian_gram ℂ a).smul (by simp [IsSelfAdjoint] : IsSelfAdjoint R)).add
      (Matrix.isHermitian_gram ℂ p) |>.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint C)).sub
      (Matrix.isHermitian_gram ℂ b)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHermitian fun d =>
    RCLike.nonneg_iff.mpr ⟨?_, hHermitian.im_star_dotProduct_mulVec_self d⟩
  change 0 ≤ matrixReQuad _ d
  simp only [matrixReQuad_sub, matrixReQuad_smul, matrixReQuad_add, matrixReQuad_gram]
  exact sub_nonneg.mpr (h d)

/-- Tensorization of an all-vector one-particle form bound on one finite
label family. The full mixed matrix difference is positive semidefinite. -/
theorem coherentOccupationFormMatrix_domination [Fintype ι] (F : Fock K hbar)
    (n : ℕ) (a b p : ι → dialScreen) (C R : ℝ)
    (h : ∀ d : ι → ℂ,
      ‖∑ i, d i • b i‖ ^ 2 ≤ C * (R * ‖∑ i, d i • a i‖ ^ 2 + ‖∑ i, d i • p i‖ ^ 2)) :
    (C • ((R * (n : ℝ)) • Matrix.gram ℂ (fun i => screenExpOccupation F n (a i)) +
      coherentOccupationFormMatrix n a p) - coherentOccupationFormMatrix n a b).PosSemidef := by
  have hSchur := (gram_difference_posSemidef a b p C R h).hadamard
    (gramEntryPower_posSemidef a (n-1))
  have hScaled := hSchur.smul (a := (n : ℝ) / n.factorial) (by positivity)
  have hn := coherentOccupationFormMatrix_number F n a
  have hR : (R * (n : ℝ)) • Matrix.gram ℂ (fun i => screenExpOccupation F n (a i)) =
      R • coherentOccupationFormMatrix n a a := by rw [hn,mul_smul]
  rw [hR]
  convert hScaled using 1
  ext i j
  simp only [coherentOccupationFormMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.hadamard_apply, Complex.real_smul]
  ring

/-- The mixed quadratic estimate on the physical occupation columns, with
the number contribution measured in the original Hilbert space. -/
theorem coherentOccupationForm_domination [Fintype ι] (F : Fock K hbar)
    (n : ℕ) (a b p : ι → dialScreen) (C R : ℝ)
    (h : ∀ d : ι → ℂ,
      ‖∑ i, d i • b i‖ ^ 2 ≤ C * (R * ‖∑ i, d i • a i‖ ^ 2 + ‖∑ i, d i • p i‖ ^ 2))
    (c : ι → ℂ) :
    coherentOccupationForm n a b c ≤ C *
      (R * (n : ℝ) * ‖∑ i, c i • screenExpOccupation F n (a i)‖ ^ 2 +
        coherentOccupationForm n a p c) := by
  have hp := (coherentOccupationFormMatrix_domination F n a b p C R h).dotProduct_mulVec_nonneg c
  have hr := (RCLike.le_iff_re_im.mp hp).1
  change 0 ≤ matrixReQuad _ c at hr
  rw [matrixReQuad_sub, matrixReQuad_smul, matrixReQuad_add, matrixReQuad_smul,
    matrixReQuad_gram] at hr
  exact sub_nonneg.mp hr

end QG.Scalar.Laboratory.Enlargement
