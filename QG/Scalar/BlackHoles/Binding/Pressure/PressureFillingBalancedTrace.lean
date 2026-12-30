import QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.Perm.Finite

/-! Volume V, neutrality at polynomial cost. Equal occupied degrees and independent
occupation indices on conjugate bands, with a dimension-free trace comparison on the
original normalized occupation columns. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace TensorProduct

namespace QG.Scalar.Binding.PressureFillingBalancedTrace

/-- The normalized trace of the diagonal entries in a finite coordinate bank. -/
def average {ι : Type*} [Fintype ι] (f : ι → ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * ∑ i, f i

/-- A normalized trace of entrywise errors costs no dimension factor.
The empty bank has normalized trace zero. -/
theorem average_sub_norm_le {ι : Type*} [Fintype ι] (f g : ι → ℂ) {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ i, ‖f i - g i‖ ≤ E) :
    ‖average f - average g‖ ≤ E := by
  classical
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := by positivity
  change ‖(Fintype.card ι : ℂ)⁻¹ * ∑ i, f i -
        (Fintype.card ι : ℂ)⁻¹ * ∑ i, g i‖ ≤ E
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
    ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg hN]
  calc
    _ ≤ N⁻¹ * ∑ i, ‖f i - g i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN)
    _ ≤ N⁻¹ * ∑ _ : ι, E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (inv_nonneg.mpr hN)
    _ ≤ E := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N⁻¹ * (N * E) ≤ E
      by_cases hz : N = 0
      · simpa [hz] using hE
      · rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]

/-- The full product of independent occupation choices on the two signs of
each bin. The sign banks use the same indexing type and degree. -/
abbrev BalancedIndex {J : Type*} (ι : J → Type*) := ∀ j, ι j × ι j

private theorem average_conj {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    average (fun i => conj (f i)) = conj (average f) := by
  simp [average, map_mul, map_inv₀, map_sum]

/-- The two sign labels range independently. Their block-diagonal normalized
trace is a product of squares of the moduli of the single-sign traces. -/
theorem balanced_trace {J : Type*} [Fintype J] {ι : J → Type*} [∀ j, Fintype (ι j)]
    (d : ∀ j, ι j → ℂ) :
    average (fun s : BalancedIndex ι => ∏ j, d j (s j).1 * conj (d j (s j).2)) =
      ∏ j, (‖average (d j)‖ ^ 2 : ℝ) := by
  classical
  have hsum (j : J) :
      (∑ p : ι j × ι j, d j p.1 * conj (d j p.2)) =
        (∑ i, d j i) * (∑ i, conj (d j i)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hcard : (Fintype.card (BalancedIndex ι) : ℂ) = ∏ j, (Fintype.card (ι j) : ℂ) ^ 2 := by
    simp [Fintype.card_pi, Fintype.card_prod, pow_two]
  unfold average
  rw [hcard, Complex.ofReal_prod]
  have hprod := (Fintype.prod_sum (κ := fun j => ι j × ι j)
    (fun j p => d j p.1 * conj (d j p.2))).symm
  rw [hprod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hsum]
  apply Finset.prod_congr rfl
  intro j _
  have he : ((Fintype.card (ι j) : ℂ) ^ 2)⁻¹ * ((∑ i, d j i) * (∑ i, conj (d j i))) =
      average (d j) * average (fun i => conj (d j i)) := by
    simp only [average, pow_two]
    ring
  rw [he, average_conj, Complex.mul_conj, Complex.sq_norm]
  rfl

/-- A diagonal block containing a pair of independent occupation labels.
This is the direct sum of the two repeated-label matrices. -/
def pairedOccupationMatrix {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks A 0 0 B

private theorem pairedOccupationMatrix_permanent {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (pairedOccupationMatrix A B).permanent = A.permanent * B.permanent := by
  classical
  simp only [Matrix.permanent]
  calc
    _ = ∑ σ ∈ ((Equiv.Perm.sumCongrHom α β).range : Set (Equiv.Perm (α ⊕ β))).toFinset,
        ∏ i, pairedOccupationMatrix A B (σ i) i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hσ
      have h : ¬∀ x : α, ∃ y : α, Sum.inl y = σ (Sum.inl x) := by
        rw [Set.mem_toFinset] at hσ
        simpa only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using
          mt Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hσ
      obtain ⟨a, ha⟩ := not_forall.mp h
      rcases hx : σ (Sum.inl a) with a' | b
      · exact (ha ⟨a', hx.symm⟩).elim
      · rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a))]
        rw [hx]
        simp [pairedOccupationMatrix]
    _ = (∑ σ : Equiv.Perm α, ∏ i, A (σ i) i) *
        (∑ σ : Equiv.Perm β, ∏ i, B (σ i) i) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
      symm
      refine Finset.sum_nbij (fun σ : Equiv.Perm α × Equiv.Perm β =>
        σ.1.sumCongr σ.2) ?_ ?_ ?_ ?_
      · intro σ _
        exact Set.mem_toFinset.mpr ⟨σ, rfl⟩
      · intro σ _ τ _ h
        exact Equiv.Perm.sumCongrHom_injective h
      · intro σ hσ
        rw [Finset.mem_coe, Set.mem_toFinset] at hσ
        obtain ⟨p, rfl⟩ := hσ
        exact ⟨p, Finset.mem_univ _, rfl⟩
      · rintro ⟨σ, τ⟩ _
        rw [Fintype.prod_sum_type]
        simp [pairedOccupationMatrix]

private def entryConj {α : Type*} (A : Matrix α α ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => conj (A i j)

private theorem permanent_conj {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    (entryConj A).permanent = conj A.permanent := by
  simp only [entryConj, Matrix.of_apply, Matrix.permanent, map_sum, map_prod]

private theorem doublePermSum {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    (∑ p : Equiv.Perm α, ∑ q : Equiv.Perm α, ∏ j, M (p.symm j) (q.symm j)) =
      (Fintype.card (Equiv.Perm α) : ℂ) * M.permanent := by
  classical
  have h (q : Equiv.Perm α) :
      (∑ p : Equiv.Perm α, ∏ j, M (p.symm j) (q.symm j)) = M.permanent := by
    let e : Equiv.Perm α ≃ Equiv.Perm α := (Equiv.inv (Equiv.Perm α)).trans (Equiv.mulRight q)
    calc
      _ = ∑ p : Equiv.Perm α, ∏ i, M (e p i) i := by
        apply Finset.sum_congr rfl
        intro p _
        symm
        apply Fintype.prod_equiv q
        intro i
        simp [e, Equiv.Perm.mul_apply]
      _ = M.permanent := e.sum_comp (fun p : Equiv.Perm α => ∏ i, M (p i) i)
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The diagonal occupation coefficient is the permanent of its repeated-label
matrix multiplied by the reciprocal product of the occupation factorials. -/
def wordDiagonal {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (weight : ℝ) : ℂ :=
  (weight : ℂ) * A.permanent

/-- In a balanced occupation basis, the two words are chosen independently.
Their two occupation normalization factors multiply in the direct sum. -/
theorem paired_wordDiagonal {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (a b : ℝ) :
    wordDiagonal (pairedOccupationMatrix A B) (a * b) =
      wordDiagonal A a * wordDiagonal B b := by
  rw [wordDiagonal, pairedOccupationMatrix_permanent, Complex.ofReal_mul]
  unfold wordDiagonal
  ring

/-- Block diagonal trace of degree `n+n`, where each bank supplies a degree
`n` repeated-label matrix and the corresponding occupation factorial weight.
The normalization of the full trace is the product of the two bank dimensions. -/
theorem paired_word_trace {I : Type*} [Fintype I] {n : ℕ}
    (A : I → Matrix (Fin n) (Fin n) ℂ) (w : I → ℝ) :
    average (fun i : I × I =>
      wordDiagonal (pairedOccupationMatrix (A i.1) (entryConj (A i.2)))
        (w i.1 * w i.2)) = (‖average (fun i => wordDiagonal (A i) (w i))‖ ^ 2 : ℝ) := by
  classical
  have h (i : I) : wordDiagonal (entryConj (A i)) (w i) =
      conj (wordDiagonal (A i) (w i)) := by
    unfold wordDiagonal
    rw [permanent_conj, map_mul, Complex.conj_ofReal]
  simp only [paired_wordDiagonal, h]
  let d (i : I) := (w i : ℂ) * (A i).permanent
  change average (fun i : I × I => d i.1 * conj (d i.2)) = _
  have hsum : (∑ i : I × I, d i.1 * conj (d i.2)) =
      (∑ i, d i) * (∑ i, conj (d i)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have havg : average (fun i : I × I => d i.1 * conj (d i.2)) =
      average d * average (fun i => conj (d i)) := by
    simp only [average, Fintype.card_prod, Nat.cast_mul, hsum, mul_inv_rev]
    ring
  rw [havg, average_conj, Complex.mul_conj, Complex.sq_norm]
  rfl

/-- Use the ordered list of labels of one occupation, with repetitions. -/
def repeatedMatrix {κ σ : Type*} (A : Matrix κ κ ℂ) (word : σ → κ) : Matrix σ σ ℂ :=
  fun i j => A (word i) (word j)

private theorem repeatedMatrix_paired {κ σ τ : Type*} (A B : Matrix κ κ ℂ)
    (p : σ → κ) (q : τ → κ) :
    repeatedMatrix (pairedOccupationMatrix A B)
        (Sum.map p q) =
      pairedOccupationMatrix (repeatedMatrix A p) (repeatedMatrix B q) := by
  ext (i | i) (j | j) <;> rfl

/-- The literal diagonal of the zero-cross-block one-particle matrix in the
balanced occupation basis. `word` lists the `n` labels of each single-sign
occupation and `w` is its reciprocal product of occupation factorials. -/
def balancedDiagonal {κ : Type*} {I : Type*} {n : ℕ}
    (A B : Matrix κ κ ℂ) (word : I → Fin n → κ) (w : I → ℝ) (p : I × I) : ℂ :=
  wordDiagonal (repeatedMatrix (pairedOccupationMatrix A B) (Sum.map (word p.1) (word p.2)))
    (w p.1 * w p.2)

/-- With corresponding conjugate one-particle entries, the normalized
balanced trace is the squared modulus of the normalized degree-`n` trace. -/
theorem balancedDiagonal_average {κ : Type*} {I : Type*} [Fintype I] {n : ℕ}
    (A B : Matrix κ κ ℂ) (hB : ∀ i j, B i j = conj (A i j))
    (word : I → Fin n → κ) (w : I → ℝ) :
    average (balancedDiagonal A B word w) =
      (‖average (fun i => wordDiagonal (repeatedMatrix A (word i)) (w i))‖ ^ 2 : ℝ) := by
  have h (i : I) : repeatedMatrix B (word i) =
      entryConj (repeatedMatrix A (word i)) := by
    ext j k
    exact hB _ _
  change average (fun p => balancedDiagonal A B word w p) = _
  simp only [balancedDiagonal, repeatedMatrix_paired, h]
  exact paired_word_trace (fun i => repeatedMatrix A (word i)) w

/-- Without rank normalization the block trace is the square of the modulus
of the degree-`n` trace of one bank. -/
theorem balancedDiagonal_sum {κ : Type*} {I : Type*} [Fintype I] {n : ℕ}
    (A B : Matrix κ κ ℂ) (hB : ∀ i j, B i j = conj (A i j))
    (word : I → Fin n → κ) (w : I → ℝ) :
    (∑ p : I × I, balancedDiagonal A B word w p) =
      (‖∑ i : I, wordDiagonal (repeatedMatrix A (word i)) (w i)‖ ^ 2 : ℝ) := by
  classical
  let d (i : I) := wordDiagonal (repeatedMatrix A (word i)) (w i)
  have h (i : I) : wordDiagonal (repeatedMatrix B (word i)) (w i) = conj (d i) := by
    have hM : repeatedMatrix B (word i) =
        entryConj (repeatedMatrix A (word i)) := by
      ext j k
      exact hB _ _
    dsimp only [d]
    rw [hM, wordDiagonal, wordDiagonal, permanent_conj, map_mul, Complex.conj_ofReal]
  simp only [balancedDiagonal, repeatedMatrix_paired, paired_wordDiagonal, h]
  change (∑ p : I × I, d p.1 * conj (d p.2)) = (‖∑ i : I, d i‖ ^ 2 : ℝ)
  have hsum : (∑ p : I × I, d p.1 * conj (d p.2)) =
      (∑ i, d i) * (∑ i, conj (d i)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [hsum, ← map_sum, Complex.mul_conj, Complex.sq_norm]

open private InnerSpace InnerSpace.E tensorPower tensorMap coefficientSpace tensorPoint_inner
  occupationTensor tensorMap_occupationTensor from
  QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private occupationList occupationNormalization from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

private theorem tensorMap_contraction {V : InnerSpace} (U : InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (hU : ‖U‖ ≤ 1) (k : ℕ) : ‖tensorMap U k‖ ≤ 1 := by
  induction k with
  | zero => simp [tensorMap]
  | succ k ih =>
    rw [tensorMap]
    exact (TensorProduct.norm_mapL_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hU).trans ih)

/-- Tensor telescoping for two contractions, with exactly one error term per leg. -/
private theorem tensorMap_sub_norm_le_degree {V : InnerSpace} (U D : InnerSpace.E V →L[ℂ] InnerSpace.E V)
    (hU : ‖U‖ ≤ 1) (hD : ‖D‖ ≤ 1) (k : ℕ) :
    ‖tensorMap U k - tensorMap D k‖ ≤ (k : ℝ) * ‖U - D‖ := by
  induction k with
  | zero => simp [tensorMap]
  | succ k ih =>
    let A := tensorMap U k
    let B := tensorMap D k
    change ‖TensorProduct.mapL U A - TensorProduct.mapL D B‖ ≤ _
    have h₁ : TensorProduct.mapL (U - D) A =
        TensorProduct.mapL U A - TensorProduct.mapL D A := by
      rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_left, sub_add_cancel]
    have h₂ : TensorProduct.mapL D (A - B) =
        TensorProduct.mapL D A - TensorProduct.mapL D B := by
      rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_right, sub_add_cancel]
    have hs : TensorProduct.mapL U A - TensorProduct.mapL D B =
        TensorProduct.mapL (U - D) A + TensorProduct.mapL D (A - B) := by
      rw [h₁, h₂]
      abel
    rw [hs]
    calc
      _ ≤ ‖TensorProduct.mapL (U - D) A‖ + ‖TensorProduct.mapL D (A - B)‖ :=
        norm_add_le (TensorProduct.mapL (U - D) A) (TensorProduct.mapL D (A - B))
      _ ≤ ‖U - D‖ * ‖A‖ + ‖D‖ * ‖A - B‖ :=
        add_le_add (TensorProduct.norm_mapL_le _ _) (TensorProduct.norm_mapL_le _ _)
      _ ≤ ‖U - D‖ + (k : ℝ) * ‖U - D‖ :=
        add_le_add (mul_le_of_le_one_right (norm_nonneg _) (tensorMap_contraction U hU k))
          ((mul_le_of_le_one_left (norm_nonneg _) hD).trans ih)
      _ = _ := by rw [Nat.cast_succ]; ring

/-- The change in a normalized trace of a tensor compression is at most its
degree times the one-particle operator-norm change. The columns may be any
orthonormal basis of the compressed range, including the balanced occupations. -/
theorem tensor_compression_trace_error {κ I : Type} [Fintype κ] [Fintype I]
    (k : ℕ) (U D : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (hU : ‖U‖ ≤ 1) (hD : ‖D‖ ≤ 1)
    (b : I → InnerSpace.E (tensorPower (coefficientSpace κ) k))
    (hb : ∀ i, ‖b i‖ ≤ 1) :
    let T := tensorMap (V := coefficientSpace κ) (W := coefficientSpace κ)
    ‖average (fun i => ⟪b i, T U k (b i)⟫_ℂ) -
        average (fun i => ⟪b i, T D k (b i)⟫_ℂ)‖ ≤ (k : ℝ) * ‖U - D‖ := by
  let T := tensorMap (V := coefficientSpace κ) (W := coefficientSpace κ)
  let Δ := T U k - T D k
  have hΔ : ‖Δ‖ ≤ (k : ℝ) * ‖U - D‖ := by
    exact tensorMap_sub_norm_le_degree (V := coefficientSpace κ) U D hU hD k
  dsimp only
  refine average_sub_norm_le _ _ (by positivity) ?_
  intro i
  rw [← inner_sub_right]
  change ‖⟪b i, Δ (b i)⟫_ℂ‖ ≤ _
  calc
    _ ≤ ‖b i‖ * ‖Δ (b i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖Δ (b i)‖ := mul_le_of_le_one_left (norm_nonneg _) (hb i)
    _ ≤ ‖Δ‖ * ‖b i‖ := Δ.le_opNorm _
    _ ≤ ‖Δ‖ := mul_le_of_le_one_right (norm_nonneg _) (hb i)
    _ ≤ _ := hΔ

/-- The finite coordinate Hilbert tensor power used by the occupation vectors. -/
abbrev CoordinateTensor (κ : Type) [Fintype κ] (k : ℕ) :=
  InnerSpace.E (tensorPower (coefficientSpace κ) k)

/-- Lift a one-particle map to the ordered tensor power. -/
abbrev tensorLift {κ : Type} [Fintype κ] (U : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (k : ℕ) : CoordinateTensor κ k →L[ℂ] CoordinateTensor κ k :=
  tensorMap (V := coefficientSpace κ) (W := coefficientSpace κ) U k

/-- The exact reciprocal product of factorials for a repeated occupation. -/
def occupationWeight {κ : Type*} (a : κ →₀ ℕ) : ℝ :=
  (a.prod fun _ m => (m.factorial : ℝ))⁻¹

private theorem occupationWeight_eq_tensor {κ : Type} (a : κ →₀ ℕ) :
    let k := (occupationList a).length
    let z := occupationNormalization a / (k.factorial : ℂ)
    (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * ‖z‖ ^ 2 = occupationWeight a := by
  let k := (occupationList a).length
  dsimp only
  change ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℝ) *
      ‖occupationNormalization a / (k.factorial : ℂ)‖ ^ 2 = _
  have hden : ‖a.prod (fun _ m => (Real.sqrt m.factorial : ℂ))‖ ^ 2 =
      a.prod (fun _ m => (m.factorial : ℝ)) := by
    unfold Finsupp.prod
    rw [norm_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_perm, Fintype.card_fin, occupationNormalization]
  change (k.factorial : ℝ) * ‖((Real.sqrt k.factorial : ℂ) /
      a.prod (fun _ m => (Real.sqrt m.factorial : ℂ))) / (k.factorial : ℂ)‖ ^ 2 = _
  rw [norm_div, norm_div, Complex.norm_natCast, div_pow, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), hden, occupationWeight]
  field_simp [hfac]

/-- The diagonal of the actual sorted occupation word under the tensor lift
is the permanent of its repeated-label matrix with its occupation weight. -/
theorem sorted_occupation_tensor_diagonal {κ : Type} [Fintype κ]
    (U : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (a : κ →₀ ℕ) :
    let k := (occupationList a).length
    let B := EuclideanSpace.basisFun κ ℂ
    let v := occupationTensor (V := coefficientSpace κ) B a
    let M : Matrix κ κ ℂ := Matrix.of fun i j => ⟪B i, U (B j)⟫_ℂ
    ⟪v, tensorLift U k v⟫_ℂ =
      wordDiagonal (repeatedMatrix M (occupationList a).get) (occupationWeight a) := by
  classical
  let k := (occupationList a).length
  let B := EuclideanSpace.basisFun κ ℂ
  let v := occupationTensor (V := coefficientSpace κ) B a
  let z := occupationNormalization a / (k.factorial : ℂ)
  let M : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun i j => ⟪B ((occupationList a).get i), U (B ((occupationList a).get j))⟫_ℂ
  change ⟪v, tensorMap (V := coefficientSpace κ) (W := coefficientSpace κ) U k v⟫_ℂ =
    wordDiagonal M (occupationWeight a)
  rw [tensorMap_occupationTensor]
  simp only [v, occupationTensor, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    tensorPoint_inner, Function.comp_apply, wordDiagonal]
  change z * (∑ q : Equiv.Perm (Fin k), conj z * ∑ p : Equiv.Perm (Fin k),
      ∏ j, M (p.symm j) (q.symm j)) = _
  rw [← Finset.mul_sum, Finset.sum_comm, doublePermSum, ← occupationWeight_eq_tensor a]
  have hz : z * conj z = (‖z‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.sq_norm]
  change z * (conj z * ((Fintype.card (Equiv.Perm (Fin k)) : ℂ) * M.permanent)) =
    (((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) * M.permanent
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  calc
    _ = (z * conj z) * (Fintype.card (Equiv.Perm (Fin k)) : ℂ) * M.permanent := by ring
    _ = _ := by rw [hz]; ring

private theorem permanent_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ ?_
  intro p
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.permCongr_apply]

/-- The occupation factorial product splits between the two banks. -/
theorem occupationWeight_sumElim {κ τ : Type*} (a : κ →₀ ℕ) (b : τ →₀ ℕ) :
    occupationWeight (a.sumElim b) = occupationWeight a * occupationWeight b := by
  unfold occupationWeight
  rw [Finsupp.prod_sumElim, mul_inv_rev, mul_comm]
  rfl

/-- Exact transfer of a sorted occupation diagonal to its grouped form.
The ordering equivalence records that the same repeated labels are used,
and the matrix entries refer to the original orthonormal coordinate basis. -/
theorem sorted_balanced_diagonal {κ I : Type} [Fintype κ] {n : ℕ}
    (D : EuclideanSpace ℂ (κ ⊕ κ) →L[ℂ] EuclideanSpace ℂ (κ ⊕ κ))
    (A B : Matrix κ κ ℂ) (word : I → Fin n → κ) (w : I → ℝ) (p : I × I)
    (a : (κ ⊕ κ) →₀ ℕ) (e : Fin (occupationList a).length ≃ Fin n ⊕ Fin n)
    (hword : ∀ j, (occupationList a).get j = Sum.map (word p.1) (word p.2) (e j))
    (hweight : occupationWeight a = w p.1 * w p.2)
    (hD : let E := EuclideanSpace.basisFun (κ ⊕ κ) ℂ
      ∀ i j, ⟪E i, D (E j)⟫_ℂ = pairedOccupationMatrix A B i j) :
    let v := occupationTensor (V := coefficientSpace (κ ⊕ κ))
      (EuclideanSpace.basisFun (κ ⊕ κ) ℂ) a
    ⟪v, tensorLift D (occupationList a).length v⟫_ℂ = balancedDiagonal A B word w p := by
  classical
  dsimp only
  rw [sorted_occupation_tensor_diagonal, hweight, balancedDiagonal]
  unfold wordDiagonal
  congr 1
  let C := repeatedMatrix (pairedOccupationMatrix A B) (Sum.map (word p.1) (word p.2))
  have hM : repeatedMatrix
      (Matrix.of fun i j => ⟪EuclideanSpace.basisFun (κ ⊕ κ) ℂ i,
        D (EuclideanSpace.basisFun (κ ⊕ κ) ℂ j)⟫_ℂ) (occupationList a).get = C.submatrix e e := by
    ext i j
    change ⟪EuclideanSpace.basisFun (κ ⊕ κ) ℂ ((occupationList a).get i),
      D (EuclideanSpace.basisFun (κ ⊕ κ) ℂ ((occupationList a).get j))⟫_ℂ =
      pairedOccupationMatrix A B (Sum.map (word p.1) (word p.2) (e i))
        (Sum.map (word p.1) (word p.2) (e j))
    rw [hD, hword i, hword j]
  rw [hM, permanent_reindex]

/-- To transfer the finite coefficient trace to a physical tensor compression,
identify its orthonormal occupation columns by the two independent degree-`n`
labels and its reference diagonal by the repeated-label coefficient law.
The same columns are used for the potentially off-diagonal motion. -/
theorem balanced_tensor_trace {κ I : Type} [Fintype κ] [Fintype I] {n : ℕ}
    (U D : EuclideanSpace ℂ (κ ⊕ κ) →L[ℂ] EuclideanSpace ℂ (κ ⊕ κ))
    (hU : ‖U‖ ≤ 1) (hD : ‖D‖ ≤ 1)
    (A B : Matrix κ κ ℂ) (hB : ∀ i j, B i j = conj (A i j))
    (word : I → Fin n → κ) (w : I → ℝ)
    (v : I × I → CoordinateTensor (κ ⊕ κ) (2 * n)) (hv : Orthonormal ℂ v)
    (hCoeff : ∀ p, ⟪v p, tensorLift D (2 * n) (v p)⟫_ℂ = balancedDiagonal A B word w p) :
    let trace (M : EuclideanSpace ℂ (κ ⊕ κ) →L[ℂ] EuclideanSpace ℂ (κ ⊕ κ)) :=
      average (fun p => ⟪v p, tensorLift M (2 * n) (v p)⟫_ℂ)
    trace D = (‖average (fun i => wordDiagonal (repeatedMatrix A (word i)) (w i))‖ ^ 2 : ℝ)
      ∧ ‖trace U - trace D‖ ≤ ((2 * n : ℕ) : ℝ) * ‖U - D‖ := by
  dsimp only
  constructor
  · simp_rw [hCoeff]
    exact balancedDiagonal_average A B hB word w
  · exact tensor_compression_trace_error (2 * n) U D hU hD v (fun i => (hv.norm_eq_one i).le)

end QG.Scalar.Binding.PressureFillingBalancedTrace
