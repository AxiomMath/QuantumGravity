import QG.Spectral.Columns
import QG.Spectral.Forms
import QG.Spectral.Sparse
import QG.Spectral.Normalization

/-! Coercive matrices and their form cores. The finite upper bounds use
only the entry and support hypotheses. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type} {b : HilbertBasis ι ℂ H.E} {S : Spectrum H}
    {T : ι → ι → ℂ} {d : ι → ℝ} {N : ℕ} {c C L : ℝ}

/-- The common assumptions for the positive realization and both comparisons in Volume I.
The extra smallness of the squared ratios is used only for regularity. -/
structure CoerciveMatrix (T : ι → ι → ℂ) (d : ι → ℝ) (N : ℕ) (c C L : ℝ) : Prop where
  hermitian : ∀ m n, conj (T m n) = T n m
  col : ∀ n, ∃ r : Finset ι, r.card ≤ N ∧ ∀ m, T m n ≠ 0 → m ∈ r
  weight : ∀ i, 1 ≤ d i
  pos : 0 < c
  entryConst : 0 ≤ C
  ratioConst : 0 ≤ L
  entry : ∀ m n, ‖T m n‖ ≤ C * d n
  ratio : ∀ m n, T m n ≠ 0 → d m ≤ L * d n
  coercive : ∀ (s : Finset ι) (u : ι → ℂ),
    c * (∑ i ∈ s, d i * ‖u i‖ ^ 2) ≤ (finiteMatrixForm s T u u).re

/-- The positive form realization is specified by the matrix columns and
a form core. It need not be assumed essentially self-adjoint there. -/
structure MatrixRealization (S : Spectrum H) (b : HilbertBasis ι ℂ H.E)
    (T : ι → ι → ℂ) : Prop where
  nonnegative : S.nonnegative
  columns : MatrixColumns S.operator b T
  core : IsGraphCore S.root (Submodule.span ℂ (Set.range b) : Set H.E)

theorem MatrixRealization.ofOperatorCore (hs : S.nonnegative) (h : MatrixColumns S.operator b T)
    (hc : IsGraphCore S.operator (Submodule.span ℂ (Set.range b) : Set H.E)) :
    MatrixRealization S b T := ⟨hs, h, rootCoreOfOperator hs hc⟩

theorem CoerciveMatrix.sparse (h : CoerciveMatrix T d N c C L) : SparseMatrix T N :=
  SparseMatrix.ofHermitian h.hermitian h.col

theorem CoerciveMatrix.floor (h : CoerciveMatrix T d N c C L) (s : Finset ι) (u : ι → ℂ) :
    c * (∑ i ∈ s, ‖u i‖ ^ 2) ≤ (finiteMatrixForm s T u u).re :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    le_mul_of_one_le_left (sq_nonneg _) (h.weight i)) h.pos.le).trans (h.coercive s u)

theorem rootNormPair (hs : S.nonnegative) {v w z : H.E} (hr : Graph S.root v z)
    (hw : Graph S.operator v w) : ‖z‖ ^ 2 = (⟪v,w⟫_ℂ).re :=
  (rootMoment hs hr).trans (operatorPair hw).symm

theorem MatrixRealization.lower (h : MatrixRealization S b T)
    (hb : ∀ (s : Finset ι) (u : ι → ℂ), c * (∑ i ∈ s, ‖u i‖ ^ 2) ≤ (finiteMatrixForm s T u u).re)
    {v w : H.E} (hv : Graph S.operator v w) : c * ‖v‖ ^ 2 ≤ (⟪v,w⟫_ℂ).re := by
  obtain ⟨z, hz, _⟩ := (rootSquare h.nonnegative _ _).mp hv
  obtain ⟨x, y, hxy, hx, hy⟩ := h.core.approximate hz
  rw [← rootNormPair h.nonnegative hz hv]
  refine le_of_tendsto_of_tendsto ((hx.norm.pow 2).const_mul c) (hy.norm.pow 2)
    (Eventually.of_forall fun n => ?_)
  obtain ⟨s, u, hu⟩ := exists_basis_sum b (hxy n).1
  obtain ⟨a, ha, _⟩ := h.columns.action s u
  have ha' := hu ▸ ha
  change c * ‖x n‖ ^ 2 ≤ ‖y n‖ ^ 2
  rw [rootNormPair h.nonnegative (hxy n).2 ha', ← hu, basis_sum_norm_sq, h.columns.pair ha]
  exact hb s u

theorem MatrixRealization.inverseUnique (h : MatrixRealization S b T)
    (ht : CoerciveMatrix T d N c C L) {v u w : H.E} (hv : Graph S.operator v w)
    (hu : Graph S.operator u w) : v = u := by
  have hb := h.lower ht.floor (graphSub hv hu)
  rw [sub_self, inner_zero_right, Complex.zero_re] at hb
  by_contra he
  exact (mul_pos ht.pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)))).not_ge hb

/-- A uniform entry bound on a sparse Hermitian matrix yields a bounded
self-adjoint map with its prescribed entries and lower bound. -/
theorem SparseMatrix.bounded (h : SparseMatrix T N) (b : HilbertBasis ι ℂ H.E)
    (ht : ∀ m n, conj (T m n) = T n m) (hC : 0 ≤ C) (he : ∀ m n, ‖T m n‖ ≤ C)
    (hl : ∀ (s : Finset ι) (u : ι → ℂ), c * (∑ i ∈ s, ‖u i‖ ^ 2) ≤ (finiteMatrixForm s T u u).re) :
    ∃ P : Op H, IsSelfAdjoint P ∧ ‖P‖ ≤ N * C ∧ (∀ m n, b.repr (P (b n)) m = T m n) ∧
      ∀ x : H.E, c * ‖x‖ ^ 2 ≤ (⟪x,P x⟫_ℂ).re := by
  obtain ⟨A, ha, hs, hc, ht'⟩ := exists_closed_symmetric_columns b T ht h.finiteCol
  have hcol : MatrixColumns A b T := ht'
  have hall (x : H.E) : ∃ y, Graph A x y ∧ ‖y‖ ≤ N * C * ‖x‖ := by
    obtain ⟨y, hy, z, hz, hb⟩ := h.graph ha hcol (fun _ => le_refl (1 : ℝ)) (le_refl 0) hC
      (fun i j _ => by simpa using he i j) ((unitWeight b 0 x x).mpr rfl)
    exact ⟨y, hy, (unitWeight b _ _ _).mp hz |>.symm ▸ hb⟩
  let F := A.toFun.comp (LinearMap.id.codRestrict A.domain (fun x => (hall x).choose_spec.1.choose))
  have hF (x : H.E) : Graph A x (F x) := ⟨(hall x).choose_spec.1.choose, rfl⟩
  have hbound (x : H.E) : ‖F x‖ ≤ N * C * ‖x‖ := by
    obtain ⟨y, hy, hb⟩ := hall x
    rwa [graphUnique (hF x) hy]
  let P : Op H := F.mkContinuous (N * C) hbound
  have hp (x : H.E) : Graph A x (P x) := hF x
  refine ⟨P, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y =>
    symmetricPair hs (hp x) (hp y), F.mkContinuous_norm_le (by positivity) hbound, ?_, ?_⟩
  · intro i j
    obtain ⟨y, hy, hy'⟩ := hcol j
    rw [graphUnique (hp _) hy, hy']
  · intro x
    apply hc.lower _ (hp x)
    intro v hv w hw
    obtain ⟨s, u, rfl⟩ := exists_basis_sum b hv
    rw [basis_sum_norm_sq, hcol.pair hw]
    exact hl s u

theorem CoerciveMatrix.boundedNormalization (h : CoerciveMatrix T d N c C L)
    (b : HilbertBasis ι ℂ H.E) :
    ∃ P : Op H, IsSelfAdjoint P ∧ ‖P‖ ≤ N * (C * Real.sqrt L) ∧
      (∀ m n, b.repr (P (b n)) m = normalizedEntry T d m n) ∧
      ∀ x : H.E, c * ‖x‖ ^ 2 ≤ (⟪x,P x⟫_ℂ).re :=
  (h.sparse.mono fun _ _ => entry_ne_zero_of_normalizedEntry_ne_zero).bounded b
    (normalizedEntry_hermitian _ h.hermitian)
    (mul_nonneg h.entryConst (Real.sqrt_nonneg _))
    (norm_normalizedEntry_le h.weight h.entryConst h.ratioConst h.entry h.ratio h.hermitian)
    (normalizedEntry_coercive h.weight h.coercive)

end QG.Spectral
