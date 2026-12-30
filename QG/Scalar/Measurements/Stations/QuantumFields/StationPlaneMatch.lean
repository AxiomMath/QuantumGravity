import QG.Scalar.Fields.Operators.PlaneAxes

/-! Match finite Weyl actions by the Hilbert spaces of their Gaussian averages. -/

noncomputable section
open Function
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Approximation QG.Recognition QG.Scalar.Fields

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem stationPlane_basis_countable {K : Hilbert} {η : Type} (b : HilbertBasis η ℂ K.E) :
    Countable η := by
  let B (i : η) := Metric.ball (b i) (1 / 2 : ℝ)
  have hdisj : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have hi : ⟪b i, b j⟫_ℂ = 0 := b.orthonormal.2 hij
    have hs : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, hi]
      norm_num
    nlinarith [norm_nonneg (b i - b j)]
  exact hdisj.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

private theorem stationPlane_countable_basis (K : Hilbert) (hK : ¬ FiniteDimensional ℂ K.E) :
    Nonempty (HilbertBasis ℕ ℂ K.E) := by
  obtain ⟨η, b, _⟩ := exists_hilbertBasis ℂ K.E
  let _ : Countable η := stationPlane_basis_countable b
  let _ : Infinite η := not_finite_iff_infinite.mp (fun h => by
    let _ : Fintype η := Fintype.ofFinite η
    exact hK (Module.Finite.of_basis b.toOrthonormalBasis.toBasis))
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat η
  obtain ⟨e⟩ := Function.Embedding.antisymm (Infinite.natEmbedding η) ⟨g,hg⟩
  refine ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_⟩
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, b.dense_span]

theorem stationPlane_match {H K : Hilbert} {n : ℕ} (A : PlaneAction H n) (B : PlaneAction K n)
    (e : A.spectator.E ≃ₗᵢ[ℂ] B.spectator.E) :
    ∃ U : Unitary H K, ∀ a v, B.W a (U v) = U (A.W a v) := by
  let f (p : PhaseSpace n × A.spectator.E) := A.W p.1 (A.includeGround p.2)
  let g (p : PhaseSpace n × A.spectator.E) := B.W p.1 (B.includeGround (e p.2))
  have hf : Total f := (totalSpan f).mpr A.orbit_total
  have hg : Total g := (totalSpan g).mpr (B.orbit_total.mono (Submodule.span_mono (by
    rintro _ ⟨⟨a,v⟩,rfl⟩
    obtain ⟨u,rfl⟩ := e.surjective v
    exact ⟨(a,u),rfl⟩)))
  have hGram : Matrix.gram ℂ f = Matrix.gram ℂ g := by
    ext p q
    simp only [Matrix.gram_apply, f, g, A.undo, B.undo, A.mul, B.mul, inner_smul_right,
      A.vacuum, B.vacuum, e.inner_map_map]
  obtain ⟨U, hU⟩ := totalEquiv hf hg hGram
  refine ⟨U, fun a v => ?_⟩
  let left := (B.W a).toLinearIsometry.toContinuousLinearMap.comp U.toLinearIsometry.toContinuousLinearMap
  let right := U.toLinearIsometry.toContinuousLinearMap.comp (A.W a).toLinearIsometry.toContinuousLinearMap
  have hEq : left = right := by
    apply onTotal hf
    rintro ⟨b,w⟩
    change B.W a (U (f (b,w))) = U (A.W a (f (b,w)))
    rw [hU]
    change B.W a (B.W b (B.includeGround (e w))) = U (A.W a (A.W b (A.includeGround w)))
    rw [A.mul, B.mul, map_smul]
    change _ = _ • U (f (a+b,w))
    rw [hU]
  exact DFunLike.congr_fun hEq v

theorem stationPlane_match_infinite {H K : Hilbert} {n : ℕ}
    (A : PlaneAction H n) (B : PlaneAction K n)
    (hA : ¬ FiniteDimensional ℂ A.spectator.E) (hB : ¬ FiniteDimensional ℂ B.spectator.E) :
    ∃ U : Unitary H K, ∀ a v, B.W a (U v) = U (A.W a v) := by
  obtain ⟨bA⟩ := stationPlane_countable_basis A.spectator hA
  obtain ⟨bB⟩ := stationPlane_countable_basis B.spectator hB
  exact stationPlane_match A B (bA.repr.trans bB.repr.symm)

end QG.Scalar.Measurements.Stations
