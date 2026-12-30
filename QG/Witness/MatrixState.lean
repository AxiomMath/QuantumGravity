import QG.Witness.Sections

/-! Reconstruct a normal density from all basis entries of a positive
trace-one matrix. The Gram space is an auxiliary Hilbert space, with
no choice of its coordinates needed by the physical readings. -/

noncomputable section
open Filter InnerProductSpace
open scoped InnerProductSpace ENNReal ComplexConjugate ComplexOrder
namespace QG.Witness
open ScalarModel Recognition

variable {K : Hilbert} {ι : Type} (b : HilbertBasis ι ℂ K.E)

/-- Parseval in the auxiliary coordinate followed by Parseval in the
system coordinate. The basis sizes can differ or be finite. -/
theorem densityOfMatrix {C : Matrix ι ι ℂ} (hc : C.PosSemidef)
    (ht : HasSum (fun i => (C i i).re) 1) :
    ∃ σ : Density K.E, ∀ i j, σ.read (matrixUnit b i j) = C i j := by
  let A : QG.Kernel ι := ⟨C,hc⟩
  obtain ⟨β,d,_⟩ := exists_hilbertBasis ℂ A.Space
  have hv : HasSum (fun i => ‖A.vector i‖ ^ 2) 1 := by
    apply ht.congr_fun
    intro i
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),QG.Kernel.inner_vector]
    rfl
  let m := fun i k => ⟪d k,A.vector i⟫_ℂ
  have hrow (i : ι) : HasSum (fun k => ‖m i k‖ ^ 2) (‖A.vector i‖ ^ 2) := by
    simpa [m,HilbertBasis.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num)
      (d.repr (A.vector i))
  have hcol (k : β) : Summable (fun i => ‖m i k‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hv.summable
    intro i
    rw [← (hrow i).tsum_eq]
    exact (hrow i).summable.le_tsum k (fun _ _ => sq_nonneg _)
  let v := fun k => b.repr.symm ⟨fun i => m i k,
    (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr (by simpa using hcol k)⟩
  have he (i k) : ⟪b i,v k⟫_ℂ = m i k := by
    simp only [← HilbertBasis.repr_apply_apply, v, LinearIsometryEquiv.apply_symm_apply]
  have hw : HasSum (fun k => ‖v k‖ ^ 2) 1 := by
    apply swapSquares (f := fun i k => ‖m i k‖ ^ 2) (fun _ _ => sq_nonneg _) hrow _ hv
    intro k
    simp_rw [← he]
    exact basisSquares b (v k)
  obtain ⟨w,hw',hr⟩ := countSquares hw.summable
  rw [hw.tsum_eq] at hw'
  refine ⟨⟨w,hw'⟩, fun i j => (hr _).tsum_eq.trans ?_⟩
  have hr' := (d.hasSum_inner_mul_inner (A.vector i) (A.vector j)).tsum_eq
  rw [QG.Kernel.inner_vector] at hr'
  apply Eq.trans _ hr'
  apply tsum_congr
  intro k
  rw [matrixUnit,rankOne_apply,inner_smul_right,← inner_conj_symm (v k) (b i),he,he]
  simp only [m,inner_conj_symm,mul_comm]

theorem entryPositive {α : Type} {v : α → K.E} (hs : Summable (fun n => ‖v n‖ ^ 2)) :
    (Matrix.of (fun i j => ∑' n, ⟪v n,matrixUnit b i j (v n)⟫_ℂ)).PosSemidef := by
  have hl (i j) : Tendsto (fun s : Finset α =>
      ∑ n ∈ s, ⟪v n,matrixUnit b i j (v n)⟫_ℂ) atTop
      (nhds (∑' n, ⟪v n,matrixUnit b i j (v n)⟫_ℂ)) :=
    (Summable.of_norm_bounded (hs.mul_left ‖matrixUnit b i j‖)
      (fun n => diagonalBound (T := matrixUnit b i j) le_rfl (v n))).hasSum
  let u : α → ι → ℂ := fun n i => ⟪b i,v n⟫_ℂ
  have ht : Tendsto (fun s : Finset α => ∑ n ∈ s, Matrix.gram ℂ (u n)) atTop
      (nhds (Matrix.of (fun i j => ∑' n, ⟪v n,matrixUnit b i j (v n)⟫_ℂ))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hl i j).congr fun s => ?_
    simp only [Matrix.sum_apply, Matrix.gram_apply, matrixUnit, rankOne_apply, inner_smul_right,
      RCLike.inner_apply, u, inner_conj_symm, mul_comm]
  exact Matrix.posSemidef_is_closed.mem_of_tendsto ht
    (Eventually.of_forall fun s => Matrix.posSemidef_sum _ fun n _ => gram_positive _)

end QG.Witness
