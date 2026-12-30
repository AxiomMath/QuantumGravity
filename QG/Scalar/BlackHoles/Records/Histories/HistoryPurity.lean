import QG.Scalar.BlackHoles.Records.Histories.HistoryVariance
import QG.Scalar.BlackHoles.Records.Histories.HistoryParents

/-! The two reduced purities of the actual retained pure column. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {A : Type*} [Fintype A]

/-- The retained amplitudes with body rows indexed by end level and columns
indexed by the selected history and the old register. -/
def selectedHistoryColumn (z : Draw t) (S : Finset (Path t)) (m : ℕ)
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    Matrix (Σ e : Fin (s₀ + 1), Fin (D d R e.val)) (↥S × A) ℂ :=
  Matrix.of fun b p =>
    if he : prior t p.1.val m = b.1.val then
      (historyPrefixAtLevel t z p.1.val m he * V) b.2 p.2
    else 0

/-- Tracing out the selected history and the old register gives the selected
body matrices in their respective end-level blocks. -/
theorem selectedHistoryColumn_body_gram (z : Draw t) (S : Finset (Path t)) (m : ℕ)
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    selectedHistoryColumn t z S m V * (selectedHistoryColumn t z S m V)ᴴ =
      Matrix.blockDiagonal' (fun e : Fin (s₀ + 1) =>
        selectedHistoryMatrix t z S m e.val (fun _ => V * Vᴴ)) := by
  ext a b
  obtain ⟨e, i⟩ := a
  obtain ⟨f, j⟩ := b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hef : e = f
  · subst f
    rw [Matrix.blockDiagonal'_apply_eq, selectedHistoryMatrix, Matrix.sum_apply,
      ← Finset.sum_coe_sort S (fun π => selectedHistoryTerm t z π m e.val (V * Vᴴ) i j)]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : prior t π.val m = e.val
    · let P := historyPrefixAtLevel t z π.val m hπ
      have hgram : (P * V) * (P * V)ᴴ = P * (V * Vᴴ) * Pᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hentry := congrFun (congrFun hgram i) j
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, selectedHistoryColumn,
        Matrix.of_apply, selectedHistoryTerm, dite_eq_left hπ, P] using hentry
    · simp [selectedHistoryColumn, selectedHistoryTerm, hπ]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hef]
    refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases hπ : prior t π.val m = e.val
    · have hπ' : prior t π.val m ≠ f.val := fun h => hef (Fin.ext (hπ.symm.trans h))
      simp [selectedHistoryColumn, hπ']
    · simp [selectedHistoryColumn, hπ]

private theorem historyBlockDiagonal_frobenius_sq {I : Type*} {B : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (B i)] (T : ∀ i, Matrix (B i) (B i) ℂ) :
    ‖Matrix.blockDiagonal' T‖ ^ 2 = ∑ i, ‖T i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← plateTrace_frobenius_sq, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul, Matrix.trace_blockDiagonal']
  simp only [plateTrace_frobenius_sq, Complex.ofReal_sum]

/-- The purity on the old register and selected histories equals the sum of
the body purities over all end levels. This holds for each draw separately. -/
theorem selectedHistoryColumn_reduced_purity (z : Draw t) (S : Finset (Path t)) (m : ℕ)
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    ‖(selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V‖ ^ 2 =
      ∑ e : Fin (s₀ + 1), ‖selectedHistoryMatrix t z S m e.val (fun _ => V * Vᴴ)‖ ^ 2 := by
  rw [rectangular_gram_frobenius_sq, selectedHistoryColumn_body_gram,
    historyBlockDiagonal_frobenius_sq]

end QG.Scalar.Records
