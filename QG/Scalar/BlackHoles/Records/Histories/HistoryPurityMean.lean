import QG.Scalar.BlackHoles.Records.Histories.HistoryPurity
import QG.Scalar.BlackHoles.Records.Histories.PathPhase

/-! Exact mean on the selected histories and old register. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {A : Type*}

private theorem selectedHistoryColumn_apply_pathVector (z : Draw t) (S : Finset (Path t))
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (e : Fin (s₀ + 1)) (i : Fin (D d R e.val)) (π : ↥S) (a : A) :
    selectedHistoryColumn t z S m V ⟨e, i⟩ (π, a) =
      if prior t π.val m = e.val then
        pathVector t z π.val m (inputColumn (fun j => V j a)) i.val
      else 0 := by
  by_cases he : prior t π.val m = e.val
  · simp only [selectedHistoryColumn, Matrix.of_apply, dite_eq_left he, ite_eq_left he]
    let i' := i.cast (congrArg (D d R) he.symm)
    have hh := congrFun (prefixMatrix_mulVec t z π.val hm (fun j => V j a)) i'
    simpa only [historyPrefixAtLevel, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
      Matrix.mulVec_apply, dotProduct, Matrix.row_apply, i', Fin.val_cast] using hh
  · simp [selectedHistoryColumn, he]

private theorem selectedHistoryColumn_gram_same_path (z : Draw t) (S : Finset (Path t))
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (π : ↥S) (a b : A) :
    ((selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V) (π, a) (π, b) =
      pathPair t z π.val m (inputColumn (fun j => V j b)) (inputColumn (fun j => V j a)) := by
  let e : Fin (s₀ + 1) := ⟨prior t π.val m, Nat.lt_succ_of_le
    ((prior_antitone t π.val (Nat.zero_le m)).trans_eq (prior_zero t π.val))⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single e]
  · simp only [Matrix.conjTranspose_apply, selectedHistoryColumn_apply_pathVector t z S hm,
      ite_eq_left (show prior t π.val m = e.val from rfl)]
    rw [pathPair, levelPair, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro f _ hfe
    have hf : prior t π.val m ≠ f.val := fun h => hfe (Fin.ext h.symm)
    simp [Matrix.conjTranspose_apply, selectedHistoryColumn_apply_pathVector t z S hm, hf]
  · simp

/-- On a fixed suffix, the mean reduced matrix on the selected histories and
old register is block diagonal in the selected path. Each block is the
original old density multiplied by the exact prefix law. -/
theorem selectedHistoryColumn_gram_average (hR : 0 < R) (S : Finset (Path t))
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ u : t.Port, m ≤ u.val → π u = τ u)
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    uniformMatrixAverage (fun z => (selectedHistoryColumn t z S m V)ᴴ *
      selectedHistoryColumn t z S m V) =
      (Matrix.blockDiagonal (fun π : ↥S => (pathLaw t π.val m : ℂ) • (Vᴴ * V))).submatrix
        (Equiv.prodComm ↥S A) (Equiv.prodComm ↥S A) := by
  ext x y
  obtain ⟨π, a⟩ := x
  obtain ⟨π', b⟩ := y
  simp only [uniformMatrixAverage, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap]
  by_cases he : π = π'
  · subst π'
    simp only [Matrix.blockDiagonal_apply_eq, selectedHistoryColumn_gram_same_path t _ _ hm]
    rw [pathPair_moment t hR π.val _ _ hm, inputColumn_pair]
    simp only [pathLaw, Complex.ofReal_prod, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    congr 1
    · exact Finset.prod_congr rfl fun u _ => by split_ifs <;> simp
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ he]
    have hdiff : ∃ u : t.Port, u.val < m ∧ π.val u ≠ π'.val u := by
      by_contra! h
      apply he
      apply Subtype.ext
      funext u
      by_cases hu : u.val < m
      · exact h u hu
      · exact (hS π.val π.property u (Nat.le_of_not_gt hu)).trans
          (hS π'.val π'.property u (Nat.le_of_not_gt hu)).symm
    obtain ⟨u, hu, hp⟩ := hdiff
    simp only [Matrix.mul_apply, Fintype.sum_sigma, stepAverage_sum, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i _ => ?_
    simp only [selectedHistoryColumn_apply_pathVector t _ _ hm]
    by_cases hπ : prior t π.val m = e.val
    · by_cases hπ' : prior t π'.val m = e.val
      · simp only [hπ, hπ', ite_true]
        simpa only [Complex.star_def, mul_comm] using pathVector_cross_average_zero t π'.val π.val
          (inputColumn (fun j => V j b)) (inputColumn (fun j => V j a))
          i.val i.val hm u hu hp.symm
      · simp [hπ', uniformAverage]
    · simp [hπ, uniformAverage]

private theorem historyFrobenius_sq_submatrix_equiv {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I I ℂ) (e : J ≃ I) :
    ‖M.submatrix e e‖ ^ 2 = ‖M‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← plateTrace_frobenius_sq, ← plateTrace_frobenius_sq, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
    e.sum_comp (fun i => (M * Mᴴ) i i)

private theorem historyFrobenius_sq_blockDiagonal {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (M : I → Matrix J J ℂ) :
    ‖Matrix.blockDiagonal M‖ ^ 2 = ∑ i, ‖M i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← plateTrace_frobenius_sq, Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]
  simp only [plateTrace_frobenius_sq, Complex.ofReal_sum]

/-- The mean purity is the initial body purity times the sum of squared
selected prefix weights. This is the identical-path term in the early
second-moment bound. -/
theorem selectedHistoryColumn_gram_average_purity [Fintype A] (hR : 0 < R)
    (S : Finset (Path t)) {m : ℕ} (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ u : t.Port, m ≤ u.val → π u = τ u)
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    ‖uniformMatrixAverage (fun z => (selectedHistoryColumn t z S m V)ᴴ *
      selectedHistoryColumn t z S m V)‖ ^ 2 =
      ‖V * Vᴴ‖ ^ 2 * ∑ π ∈ S, pathLaw t π m ^ 2 := by
  rw [selectedHistoryColumn_gram_average t hR S hm τ hS V,
    historyFrobenius_sq_submatrix_equiv, historyFrobenius_sq_blockDiagonal]
  have hweight (π : ↥S) : ‖(pathLaw t π.val m : ℂ)‖ = pathLaw t π.val m :=
    Complex.norm_of_nonneg (pathLaw_nonneg t hR π.val m)
  simp_rw [norm_smul, hweight, mul_pow, rectangular_gram_frobenius_sq]
  rw [← Finset.sum_mul, Finset.sum_coe_sort S (fun π => pathLaw t π m ^ 2), mul_comm]

end QG.Scalar.Records
