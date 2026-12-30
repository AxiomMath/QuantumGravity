import QG.Scalar.BlackHoles.Records.Memory.Alignment
import QG.Scalar.BlackHoles.Records.Memory.Roots

/-! Align finite purification columns using only their normal state readings. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Records
open QG.ScalarModel

variable {H K L : Hilbert} {ι : Type} [Fintype ι]

private def basisConj (e : OrthonormalBasis ι ℂ H.E) (z : H.E) : H.E :=
  e.repr.symm (WithLp.toLp 2 fun i => conj (e.repr z i))

private theorem basisConj_inner (e : OrthonormalBasis ι ℂ H.E) (z w : H.E) :
    ⟪basisConj e z, basisConj e w⟫_ℂ = ⟪w, z⟫_ℂ := by
  rw [basisConj, basisConj, e.repr.symm.inner_map_map, ← e.repr.inner_map_map w z]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪conj (e.repr z i), conj (e.repr w i)⟫_ℂ = ⟪e.repr w i, e.repr z i⟫_ℂ
  rw [RCLike.inner_apply', RCLike.inner_apply', Complex.conj_conj, mul_comm]

private theorem basisConj_norm_sub (e : OrthonormalBasis ι ℂ H.E) (z w : H.E) :
    ‖basisConj e z - basisConj e w‖ = ‖z - w‖ := by
  rw [basisConj, basisConj, ← map_sub, e.repr.symm.norm_map, ← e.repr.norm_map (z - w), map_sub]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖conj (e.repr z i) - conj (e.repr w i)‖ ^ 2 = ‖e.repr z i - e.repr w i‖ ^ 2
  rw [← map_sub, Complex.norm_conj]

/-- The conjugated root column has the index order of the outer-product readings. -/
def rootColumn (ρ : State H) (e : OrthonormalBasis ι ℂ H.E) (i : ι) : H.E :=
  basisConj e (densityRoot ρ (e i))

theorem rootColumn_inner (ρ : State H) (e : OrthonormalBasis ι ℂ H.E) (i j : ι) :
    ⟪rootColumn ρ e i, rootColumn ρ e j⟫_ℂ = ρ.read (outer (e i) (e j)) := by
  have h : ⟪densityRoot ρ (e j), densityRoot ρ (e i)⟫_ℂ =
      ⟪e j, densityRoot ρ (densityRoot ρ (e i))⟫_ℂ :=
    (root_selfAdjoint ρ).isSymmetric (e j) (densityRoot ρ (e i))
  rw [rootColumn, rootColumn, basisConj_inner, h, ← mul_apply_eq_comp, root_square,
    densityOperator_entry]

/-- State distance bounds the squared separation of aligned columns with Gram scale `d`. -/
theorem align_of_read [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    [FiniteDimensional ℂ L.E] (ρ σ : State H) (e : OrthonormalBasis ι ℂ H.E)
    (x : ι → K.E) (y : ι → L.E) {d : ℝ} (hd : 0 < d)
    (hx : ∀ i j, ⟪x i, x j⟫_ℂ = (d : ℂ) * ρ.read (outer (e i) (e j)))
    (hy : ∀ i j, ⟪y i, y j⟫_ℂ = (d : ℂ) * σ.read (outer (e i) (e j))) :
    ∃ (M : Hilbert) (U : Iso K M) (V : Iso L M), FiniteDimensional ℂ M.E ∧
      (∑ i, ‖U (x i) - V (y i)‖ ^ 2) ≤ d * predual ρ σ := by
  let f (ω : State H) (i : ι) := (Real.sqrt d : ℂ) • rootColumn ω e i
  have hf (ω : State H) (i j : ι) :
      ⟪f ω i, f ω j⟫_ℂ = (d : ℂ) * ω.read (outer (e i) (e j)) := by
    dsimp only [f]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, rootColumn_inner,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
  have hx' : Matrix.gram ℂ x = Matrix.gram ℂ (f ρ) := by
    ext i j
    exact (hx i j).trans (hf ρ i j).symm
  have hy' : Matrix.gram ℂ y = Matrix.gram ℂ (f σ) := by
    ext i j
    exact (hy i j).trans (hf σ i j).symm
  obtain ⟨M, U, V, hM, hUV⟩ := purification_alignment (H := H) x y (f ρ) (f σ) hx' hy'
  refine ⟨M, U, V, hM, ?_⟩
  calc
    _ = ∑ i, ‖f ρ i - f σ i‖ ^ 2 := hUV
    _ = d * ∑ i, ‖densityRoot ρ (e i) - densityRoot σ (e i)‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [f]
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hd.le, rootColumn, rootColumn, basisConj_norm_sub]
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_distance ρ σ e) hd.le

end QG.Scalar.Records
