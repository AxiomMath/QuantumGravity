import QG.Foundations.Targets

/-! A common model for the infinite complements. -/

noncomputable section
open TopologicalSpace
open scoped InnerProductSpace

namespace QG.Registration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SeparableSpace H]

/-- Disjoint open balls count the basis even when its original index is large. -/
theorem countableBasisIndex {ι : Type*} (b : HilbertBasis ι ℂ H) : Countable ι := by
  apply Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 3))
  · intro i j hij
    apply Metric.ball_disjoint_ball
    have h : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), b.orthonormal.2 hij,
        b.orthonormal.1 i, b.orthonormal.1 j]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  · exact fun _ => Metric.isOpen_ball
  · exact fun _ => Metric.nonempty_ball.mpr (by norm_num)

variable [CompleteSpace H]

def natBasis (hH : ¬FiniteDimensional ℂ H) : HilbertBasis ℕ ℂ H := by
  classical
  apply Classical.choice
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have : Countable ι := countableBasisIndex b
  have : Infinite ι := by
    constructor
    intro hfin
    let _ := Fintype.ofFinite ι
    exact hH b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let e : ℕ ≃ ι := Classical.choice inferInstance
  refine ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_⟩
  rw [e.surjective.range_comp, b.dense_span]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [SeparableSpace F]

def equivOfSeparableInfinite (hF : ¬FiniteDimensional ℂ F) (hH : ¬FiniteDimensional ℂ H) :
    F ≃ₗᵢ[ℂ] H :=
  (natBasis hF).repr.trans (natBasis hH).repr.symm

def euclideanEmbedding (hH : ¬FiniteDimensional ℂ H) (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H :=
  let ho := (natBasis hH).orthonormal.comp (Fin.val : Fin n → ℕ) Fin.val_injective
  ho.orthogonalFamily.linearIsometry.comp
    (lpPiLpₗᵢ (p := 2) (fun _ : Fin n => ℂ) ℂ).symm.toLinearIsometry

omit [CompleteSpace H] [SeparableSpace H] in
theorem infiniteComplement (hH : ¬FiniteDimensional ℂ H) (V : Submodule ℂ H)
    [FiniteDimensional ℂ V] : ¬FiniteDimensional ℂ Vᗮ := by
  intro hfin
  let e := V.orthogonalDecomposition.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)
  exact hH (FiniteDimensional.of_injective e.toLinearMap e.injective)

/-- Extend any isometry between finite subspaces onto the ambient spaces. -/
theorem extendSubspaces (hF : ¬FiniteDimensional ℂ F) (hH : ¬FiniteDimensional ℂ H)
    {V : Submodule ℂ F} {W : Submodule ℂ H} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (u : V ≃ₗᵢ[ℂ] W) :
    ∃ J : F ≃ₗᵢ[ℂ] H, ∀ x : V, J x = (u x : H) := by
  let c := equivOfSeparableInfinite (infiniteComplement hF V) (infiniteComplement hH W)
  let pair := LinearIsometryEquiv.withLpProdCongr 2 u c
  refine ⟨(V.orthogonalDecomposition.trans pair).trans W.orthogonalDecomposition.symm, ?_⟩
  intro x
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    Submodule.orthogonalDecomposition_apply, Submodule.orthogonalDecomposition_symm_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property]
  simp [pair]

end QG.Registration
