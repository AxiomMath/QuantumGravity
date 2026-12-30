import QG.Witness.MatrixEntries

/-! Square presentations on arbitrary index sets. Only countably many
terms can be nonzero. Matrix coefficients recover all bounded readings. -/

noncomputable section
open InnerProductSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace QG.Witness
open ScalarModel Recognition

variable {K : Hilbert} {α β ι : Type}

/-- A change of summation order for nonnegative square arrays. -/
theorem swapSquares {f : α → β → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    {g : α → ℝ} {h : β → ℝ} (hg : ∀ i, HasSum (f i) (g i))
    (hh : ∀ j, HasSum (fun i => f i j) (h j)) {r : ℝ} (hs : HasSum g r) :
    HasSum h r := by
  have ht : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun p => hf p.1 p.2)).mpr
      ⟨fun i => (hg i).summable, hs.summable.congr fun i => (hg i).tsum_eq.symm⟩
  have he := ht.tsum_comm
  simp_rw [fun i => (hg i).tsum_eq, fun j => (hh j).tsum_eq, hs.tsum_eq] at he
  exact he ▸ (ht.prod_symm.prod.congr fun j => (hh j).tsum_eq).hasSum

theorem basisSquares (b : HilbertBasis ι ℂ K.E) (x : K.E) :
    HasSum (fun i => ‖⟪b i,x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [HilbertBasis.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)

theorem diagonalSquares (u v : K.E) :
    ⟪v,rankOne ℂ u u v⟫_ℂ = (↑(‖⟪u,v⟫_ℂ‖ ^ 2) : ℂ) := by
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm v u, mul_comm, Complex.conj_mul',
    Complex.ofReal_pow]

theorem rowSquares {v : α → K.E} (hs : Summable (fun i => ‖v i‖ ^ 2)) (u : K.E) :
    Summable (fun i => ‖⟪u,v i⟫_ℂ‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hs.mul_left (‖u‖ ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

/-- Recover the total mass of the second presentation from the first. -/
theorem squareMass {v : α → K.E} {w : β → K.E} (hv : Summable (fun i => ‖v i‖ ^ 2))
    (h : ∀ u, HasSum (fun i => ⟪w i,rankOne ℂ u u (w i)⟫_ℂ)
      (∑' n, ⟪v n,rankOne ℂ u u (v n)⟫_ℂ)) :
    HasSum (fun i => ‖w i‖ ^ 2) (∑' n, ‖v n‖ ^ 2) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ K.E
  have total := swapSquares (f := fun n j => ‖⟪b j,v n⟫_ℂ‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun n => basisSquares b (v n)) (fun j => (rowSquares hv (b j)).hasSum) hv.hasSum
  apply swapSquares (f := fun j i => ‖⟪b j,w i⟫_ℂ‖ ^ 2) (fun _ _ => sq_nonneg _)
    _ (fun i => basisSquares b (w i)) total
  intro j
  apply Complex.hasSum_ofReal.mp
  simpa only [diagonalSquares, ← Complex.ofReal_tsum] using h (b j)

def truncate (b : HilbertBasis ι ℂ K.E) (s : Finset ι) : Op K :=
  ∑ i ∈ s, rankOne ℂ (b i) (b i)

theorem truncateApply (b : HilbertBasis ι ℂ K.E) (s : Finset ι) (x : K.E) :
    truncate b s x = ∑ i ∈ s, ⟪b i,x⟫_ℂ • b i := by
  simp only [truncate, sum_apply, rankOne_apply]

theorem truncateStrong (b : HilbertBasis ι ℂ K.E) (x : K.E) :
    Tendsto (fun s => truncate b s x) atTop (𝓝 x) := by
  simp only [truncateApply, ← HilbertBasis.repr_apply_apply]
  exact b.hasSum_repr x

theorem truncateBound (b : HilbertBasis ι ℂ K.E) (s : Finset ι) : ‖truncate b s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have he : ⟪truncate b s x,truncate b s x⟫_ℂ = ⟪truncate b s x,x⟫_ℂ := by
    rw [truncateApply, sum_inner, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_left, inner_smul_left, b.orthonormal.inner_right_sum _ hi]
  have hr := congrArg Complex.re he
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  have h := hr.trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  nlinarith [norm_nonneg x]

theorem truncatedReadLimit {v : α → K.E} (hs : Summable (fun i => ‖v i‖ ^ 2))
    (b : HilbertBasis ι ℂ K.E) (T : Op K) :
    Tendsto (fun s => ∑' i, ⟪v i,T (truncate b s (v i))⟫_ℂ)
      atTop (𝓝 (∑' i, ⟪v i,T (v i)⟫_ℂ)) := by
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left ‖T‖)
  · intro i
    exact tendsto_const_nhds.inner (𝕜 := ℂ)
      ((T.continuous.tendsto _).comp (truncateStrong b (v i)))
  refine Eventually.of_forall fun s i => diagonalBound (T := T.comp (truncate b s)) ?_ (v i)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (truncateBound _ _))

theorem testSquares {v : α → K.E} {w : β → K.E}
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (hw : Summable (fun i => ‖w i‖ ^ 2))
    (he : ∀ u z, HasSum (fun i => ⟪w i,rankOne ℂ u z (w i)⟫_ℂ)
      (∑' n, ⟪v n,rankOne ℂ u z (v n)⟫_ℂ)) (T : Op K) :
    HasSum (fun i => ⟪w i,T (w i)⟫_ℂ) (∑' n, ⟪v n,T (v n)⟫_ℂ) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ K.E
  have hs := (Summable.of_norm_bounded (hw.mul_left ‖T‖)
    fun i => diagonalBound (T := T) le_rfl (w i)).hasSum
  suffices h : (∑' i, ⟪w i,T (w i)⟫_ℂ) = (∑' n, ⟪v n,T (v n)⟫_ℂ) from h ▸ hs
  apply tendsto_nhds_unique (truncatedReadLimit hw b T)
  apply (truncatedReadLimit hv b T).congr
  intro s
  have left := hasSum_sum (s := s) fun j _ =>
    (Summable.of_norm_bounded (hv.mul_left ‖rankOne ℂ (T (b j)) (b j)‖)
      fun i => diagonalBound (T := rankOne ℂ (T (b j)) (b j)) le_rfl (v i)).hasSum
  have right := hasSum_sum (s := s) fun j _ => he (T (b j)) (b j)
  simpa only [truncateApply, map_sum, inner_sum, rankOne_apply, map_smul] using
    left.tsum_eq.trans right.tsum_eq.symm

end QG.Witness
