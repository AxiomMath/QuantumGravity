import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralGram

/-! Selected history weights and retained entropy depend only on the input
body density. An eigenbasis of the input column Gram can therefore be
used in the numerical entropy comparison. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

private theorem normalizedPSD_entropy_roots {ι : Type} [Fintype ι] [dec : DecidableEq ι]
    (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hw : 0 < G.trace.re) :
    entropy (normalizedPSDState G hG hw) =
      (G.charpoly.roots.map (fun z => entropyWeight (z.re / G.trace.re))).sum := by
  have hd : dec = Classical.decEq ι := Subsingleton.elim _ _
  subst dec
  rw [centralPSD_entropy_eigenvalues, hG.isHermitian.roots_charpoly_eq_eigenvalues,
    Multiset.map_map]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  rfl

/-- The two normalized reductions of a rectangular amplitude matrix have
equal entropy. The extra roots in their characteristic polynomials are zero
and contribute nothing, including when the carriers have different sizes. -/
theorem normalizedGram_entropy_eq_body {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (W : Matrix κ ι ℂ) (hw : 0 < (Wᴴ * W).trace.re) :
    entropy (normalizedPSDState (Wᴴ * W) (Matrix.posSemidef_conjTranspose_mul_self W) hw) =
    entropy (normalizedPSDState (W * Wᴴ) (Matrix.posSemidef_self_mul_conjTranspose W)
      (by simpa only [Matrix.trace_mul_comm W Wᴴ] using hw)) := by
  have hpoly := Matrix.charpoly_mul_comm' Wᴴ W
  have hroots := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero)] at hroots
  have hweight := congrArg Complex.re (Matrix.trace_mul_comm W Wᴴ)
  have hs := congrArg (fun s : Multiset ℂ =>
    (s.map (fun z => entropyWeight (z.re / (Wᴴ * W).trace.re))).sum) hroots
  rw [normalizedPSD_entropy_roots, normalizedPSD_entropy_roots, hweight]
  simpa only [Multiset.map_add, Multiset.sum_add, Polynomial.roots_X_pow, Multiset.nsmul_singleton,
    Multiset.map_replicate, Complex.zero_re, zero_div, entropyWeight, neg_zero,
    zero_mul, Multiset.sum_replicate, nsmul_zero, zero_add] using hs

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Two loaded matrices with the same body density give the same total
selected Born weight. -/
theorem selectedHistoryColumn_trace_of_body_eq (z : Draw t) (S : Finset (Path t))
    (m : ℕ) (X : Matrix (Fin (D d R s₀)) ι ℂ) (Y : Matrix (Fin (D d R s₀)) κ ℂ)
    (he : X * Xᴴ = Y * Yᴴ) :
    let V := selectedHistoryColumn t z S m X
    let W := selectedHistoryColumn t z S m Y
    (Vᴴ * V).trace = (Wᴴ * W).trace := by
  intro V W
  rw [Matrix.trace_mul_comm Vᴴ V, Matrix.trace_mul_comm Wᴴ W,
    selectedHistoryColumn_body_gram, selectedHistoryColumn_body_gram, he]

/-- The selected entropy is unchanged by supplying a different purification
of the same loaded body density. -/
theorem thermalPeakRetainedEntropy_of_body_eq (m : ℕ) (τ : Path t) (z : Draw t)
    (X : Matrix (Fin (D d R s₀)) ι ℂ) (Y : Matrix (Fin (D d R s₀)) κ ℂ)
    (he : X * Xᴴ = Y * Yᴴ)
    (hX : let V := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m X
      0 < (Vᴴ * V).trace.re)
    (hY : let W := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m Y
      0 < (Wᴴ * W).trace.re) :
    thermalPeakRetainedEntropy t m τ z X hX = thermalPeakRetainedEntropy t m τ z Y hY := by
  unfold thermalPeakRetainedEntropy
  dsimp only
  rw [normalizedGram_entropy_eq_body (selectedHistoryColumn t z (historyScoreGridPaths t m τ) m X) hX,
    normalizedGram_entropy_eq_body (selectedHistoryColumn t z (historyScoreGridPaths t m τ) m Y) hY,
    normalizedPSD_entropy_roots, normalizedPSD_entropy_roots]
  have hgram : selectedHistoryColumn t z (historyScoreGridPaths t m τ) m X *
      (selectedHistoryColumn t z (historyScoreGridPaths t m τ) m X)ᴴ =
      selectedHistoryColumn t z (historyScoreGridPaths t m τ) m Y *
      (selectedHistoryColumn t z (historyScoreGridPaths t m τ) m Y)ᴴ := by
    rw [selectedHistoryColumn_body_gram, selectedHistoryColumn_body_gram, he]
  rw [hgram]

/-- The incoming column Gram has a diagonal realization on the same column
index set, with unchanged loaded body density. -/
theorem loadedColumn_diagonalGram (X : Matrix (Fin (D d R s₀)) ι ℂ) :
    let hX := Matrix.posSemidef_conjTranspose_mul_self X
    let p := hX.isHermitian.eigenvalues
    ∃ Y : Matrix (Fin (D d R s₀)) ι ℂ,
      Y * Yᴴ = X * Xᴴ ∧ Yᴴ * Y = Matrix.diagonal (fun j => (p j : ℂ)) := by
  intro hX p
  let U : Matrix ι ι ℂ := hX.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    hX.isHermitian.eigenvectorUnitary.property
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp
    hX.isHermitian.eigenvectorUnitary.property
  have hdiag : Xᴴ * X = U * Matrix.diagonal (fun j => (p j : ℂ)) * Uᴴ := by
    rw [hX.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  refine ⟨X * U, ?_, ?_⟩
  · calc
      (X * U) * (X * U)ᴴ = X * (U * Uᴴ) * Xᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]
  · calc
      (X * U)ᴴ * (X * U) = Uᴴ * (Xᴴ * X) * U := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = (Uᴴ * U) * Matrix.diagonal (fun j => (p j : ℂ)) * (Uᴴ * U) := by
        rw [hdiag]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU', Matrix.one_mul, Matrix.mul_one]


/-- Keep only the nonzero eigenvalues when selecting a diagonal realization.
The remaining column cardinality is at most the initial body dimension. -/
theorem loadedColumn_diagonalGram_support (X : Matrix (Fin (D d R s₀)) ι ℂ) :
    let hX := Matrix.posSemidef_conjTranspose_mul_self X
    let p := hX.isHermitian.eigenvalues
    let I := {j // p j ≠ 0}
    (Fintype.card I ≤ D d R s₀) ∧
      ∃ Y : Matrix (Fin (D d R s₀)) I ℂ,
        Y * Yᴴ = X * Xᴴ ∧ Yᴴ * Y = Matrix.diagonal (fun j => (p j.val : ℂ)) := by
  intro hX p I
  have hcard : Fintype.card I = (Xᴴ * X).rank :=
    hX.isHermitian.rank_eq_card_non_zero_eigs.symm
  refine ⟨hcard.le.trans ((Matrix.rank_mul_le_left Xᴴ X).trans (by
    simpa using Xᴴ.rank_le_card_width)), ?_⟩
  obtain ⟨W, hW, hG⟩ := loadedColumn_diagonalGram X
  change Wᴴ * W = Matrix.diagonal (fun j => (p j : ℂ)) at hG
  let Y : Matrix (Fin (D d R s₀)) I ℂ := W.submatrix id Subtype.val
  have hzero (j : ι) (hj : p j = 0) (r : Fin (D d R s₀)) : W r j = 0 := by
    have he := congrArg Complex.re (congrFun (congrFun hG j) j)
    have hsum : (∑ a : Fin (D d R s₀), ‖W a j‖ ^ 2) = 0 := by
      rw [Matrix.diagonal_apply_eq, Complex.ofReal_re, hj, Matrix.mul_apply, Complex.re_sum] at he
      refine (Finset.sum_congr rfl fun a _ => ?_).trans he
      change ‖W a j‖ ^ 2 = (conj (W a j) * W a j).re
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hr := (Finset.single_le_sum (fun a _ => sq_nonneg ‖W a j‖)
      (Finset.mem_univ r)).trans_eq hsum
    exact norm_eq_zero.mp (le_antisymm (by nlinarith only [hr]) (norm_nonneg _))
  refine ⟨Y, ?_, ?_⟩
  · rw [← hW]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Y, Matrix.submatrix_apply, id_eq]
    rw [← Finset.subtype_univ (fun j => p j ≠ 0),
      Finset.sum_subtype_eq_sum_filter (fun j => W a j * star (W b j))]
    apply Finset.sum_filter_of_ne
    intro j _ hn
    by_contra hj
    exact hn (by rw [hzero j hj, zero_mul])
  · ext a b
    have he := congrFun (congrFun hG a.val) b.val
    change (Wᴴ * W) a.val b.val = _
    rw [he, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases he : a = b
    · subst b
      simp
    · rw [ite_eq_right he, ite_eq_right (show a.val ≠ b.val from fun h => he (Subtype.ext h))]

end QG.Scalar.Records
