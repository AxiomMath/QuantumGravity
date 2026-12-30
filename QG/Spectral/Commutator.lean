import QG.Spectral.Sparse

/-! A relative commutator estimate on the full graph of a symmetric sparse
operator. A cutoff constant off finitely many indices preserves the domain
even when only the individual columns are known. -/

noncomputable section
open Filter
open scoped InnerProductSpace ComplexConjugate
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type} {b : HilbertBasis ι ℂ H.E} {T : ι → ι → ℂ}
    {G : PartialOp H} {N : ℕ} {C : ℝ} {D : Op H} {w : ι → ℝ} {x y z : H.E}

theorem MatrixColumns.hermitian (h : MatrixColumns G b T) (hg : G.IsFormalAdjoint G)
    (i j : ι) : conj (T i j) = T j i := by
  obtain ⟨u, hu, he⟩ := h i
  obtain ⟨v, hv, hf⟩ := h j
  rw [← hf, ← he, b.repr_apply_apply, b.repr_apply_apply, inner_conj_symm]
  exact symmetricPair hg hv hu

theorem MatrixColumns.row (h : MatrixColumns G b T) (hg : G.IsFormalAdjoint G)
    (hy : Graph G x y) {s : Finset ι} (i : ι) (hs : ∀ j, T j i ≠ 0 → j ∈ s) :
    b.repr y i = ∑ j ∈ s, T i j * b.repr x j := by
  obtain ⟨u, hu, he⟩ := h i
  have heq : u = ∑ j ∈ s, b.repr u j • b j :=
    (b.hasSum_repr u).unique (hasSum_sum_of_ne_finset_zero fun j hj => by
      rw [he, show T j i = 0 by by_contra hne; exact hj (hs _ hne), zero_smul])
  rw [b.repr_apply_apply, ← symmetricPair hg hu hy, heq, basis_sum_pair]
  simp only [he, h.hermitian hg]

theorem MatrixColumns.cutDomain (h : MatrixColumns G b T)
    (hd : ∀ (x : H.E) i, b.repr (D x) i = (w i : ℂ) * b.repr x i)
    {r : ℝ} (ht : ∀ᶠ i in cofinite, w i = r) (hy : Graph G x y) :
    D x ∈ G.domain := by
  let f := D x - (r : ℂ) • x
  have hs : {i | ¬ w i = r}.Finite := eventually_cofinite.mp ht
  have hf : f = ∑ i ∈ hs.toFinset, b.repr f i • b i := by
    refine (b.hasSum_repr f).unique (hasSum_sum_of_ne_finset_zero fun i hi => ?_)
    have he : w i = r := by by_contra hn; exact hi (hs.mem_toFinset.mpr hn)
    simp only [f, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hd, he, sub_self, zero_smul]
  have hm : f ∈ G.domain := by
    rw [hf]
    exact G.domain.sum_mem fun i _ => G.domain.smul_mem _ (h i).choose_spec.1.choose
  have hx := G.domain.add_mem hm (G.domain.smul_mem (r : ℂ) hy.choose)
  simpa only [f, sub_add_cancel] using hx

theorem repr_sq_sum (b : HilbertBasis ι ℂ H.E) (v : H.E) :
    HasSum (fun i => ‖b.repr v i‖ ^ 2) (‖v‖ ^ 2) := by
  simpa using weightMoment b (fun _ => 1) ((unitWeight b 0 v v).mpr rfl)

/-- The Schur estimate for the relative commutator. Each finite output set
requires only a finite union of columns of the symmetric generator. -/
theorem SparseMatrix.commutator (h : SparseMatrix T N)
    (hg : G.IsFormalAdjoint G) (hc : MatrixColumns G b T)
    (hd : ∀ (v : H.E) i, b.repr (D v) i = (w i : ℂ) * b.repr v i)
    (hC : 0 ≤ C) (he : ∀ i j, T i j ≠ 0 → |w i - w j| * ‖T i j‖ ≤ C * |w j|)
    (hy : Graph G x y) (hz : Graph G (D x) z) :
    ‖D y - z‖ ≤ N * C * ‖D x‖ := by
  classical
  let B (i j : ι) : ℂ := (↑(w i - w j) : ℂ) * T i j
  have hsub (i j : ι) (hb : B i j ≠ 0) : T i j ≠ 0 := by
    intro h'
    exact hb (by simp [B, h'])
  have hB := h.mono hsub
  have hentry (i j : ι) (hb : B i j ≠ 0) : |(1 : ℝ)| * ‖B i j‖ ≤ C * |w j| := by
    simpa only [B, abs_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      using he i j (hsub i j hb)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  apply le_of_tendsto' (repr_sq_sum b (D y - z))
  intro t
  choose supp hsup using h.finiteCol
  let s := t.biUnion supp
  have hrow (i : ι) (hi : i ∈ t) : ∀ j, T j i ≠ 0 → j ∈ s :=
    fun j hj => Finset.mem_biUnion.mpr ⟨i, hi, hsup i j hj⟩
  have heq (i : ι) (hi : i ∈ t) :
      b.repr (D y - z) i = ∑ j ∈ s, B i j * b.repr x j := by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hd, hc.row hg hy i (hrow i hi),
      hc.row hg hz i (hrow i hi), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hd, B, Complex.ofReal_sub]
    ring
  have hbound := finiteSparseUpper B N hB.col hB.row (fun _ => 1) w C hentry s t (b.repr x)
  simp only [Complex.ofReal_one, one_mul, ← hd] at hbound
  have hm := repr_sq_sum b (D x)
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i hi =>
      congrArg (fun a : ℂ => ‖a‖ ^ 2) (heq i hi)))
    (hbound.trans (mul_le_mul_of_nonneg_left
      ((hm.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans_eq hm.tsum_eq) (sq_nonneg _)))

end QG.Spectral
