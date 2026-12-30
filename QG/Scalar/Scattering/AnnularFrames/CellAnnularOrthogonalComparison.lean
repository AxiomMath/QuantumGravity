import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Equivariant isometric comparison from mutual real Hilbert embeddings. -/

noncomputable section
open Function Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ H] [InnerProductSpace ℝ K]

variable (f : H →ₗᵢ[ℝ] K) (g : K →ₗᵢ[ℝ] H)

private abbrev embeddingRange : Submodule ℝ H := LinearMap.range g.toLinearMap

private def shiftPower : ℕ → H →ₗᵢ[ℝ] H
  | 0 => LinearIsometry.id
  | n + 1 => (g.comp f).comp (shiftPower n)

private abbrev shiftedComplement (n : ℕ) : Submodule ℝ H :=
  ((embeddingRange g)ᗮ).map (shiftPower f g n).toLinearMap

private def shiftSpace : Submodule ℝ H :=
  (⨆ n, shiftedComplement f g n).topologicalClosure

private theorem mem_shiftSpace (n : ℕ) {x : H} (hx : x ∈ (embeddingRange g)ᗮ) :
    shiftPower f g n x ∈ shiftSpace f g :=
  Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n ⟨x, hx, rfl⟩)

private theorem complement_le_shiftSpace : (embeddingRange g)ᗮ ≤ shiftSpace f g :=
  fun _ hx => mem_shiftSpace f g 0 hx

private theorem shiftSpace_invariant {x : H} (hx : x ∈ shiftSpace f g) :
    g (f x) ∈ shiftSpace f g := by
  let T := g.comp f
  have hsub : (⨆ n, shiftedComplement f g n) ≤ (shiftSpace f g).comap T.toLinearMap := by
    refine iSup_le fun n y ⟨z, hz, he⟩ => ?_
    change T y ∈ shiftSpace f g
    rw [← he]
    exact mem_shiftSpace f g (n + 1) hz
  have hclosed : IsClosed ((shiftSpace f g).comap T.toLinearMap : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact (Submodule.topologicalClosure_minimal _ hsub hclosed hx)

variable [CompleteSpace H] [CompleteSpace K]

private instance shiftSpaceComplete : CompleteSpace (shiftSpace f g) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem shiftSpace_orthogonal_le_range : (shiftSpace f g)ᗮ ≤ embeddingRange g := by
  have hclosed : IsClosed (embeddingRange g : Set H) :=
    g.isometry.isUniformInducing.isComplete_range.isClosed
  let _ : CompleteSpace (embeddingRange g) := hclosed.completeSpace_coe
  exact (Submodule.orthogonal_le (complement_le_shiftSpace f g)).trans_eq
    (Submodule.orthogonal_orthogonal (embeddingRange g))

private def comparisonMap : H →ₗ[ℝ] K :=
  g.equivRange.symm.toLinearMap.comp
    (((g.comp f).toLinearMap.comp (shiftSpace f g).starProjection.toLinearMap +
      ((shiftSpace f g)ᗮ).starProjection.toLinearMap).codRestrict (embeddingRange g) fun x =>
        Submodule.add_mem _ ⟨f ((shiftSpace f g).starProjection x), rfl⟩
          (shiftSpace_orthogonal_le_range f g (Submodule.starProjection_apply_mem _ x)))

private theorem comparisonMap_value (x : H) :
    g (comparisonMap f g x) =
      g (f ((shiftSpace f g).starProjection x)) + ((shiftSpace f g)ᗮ).starProjection x := by
  change ((g.equivRange (g.equivRange.symm _)).val : H) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private def comparisonIsometry : H →ₗᵢ[ℝ] K where
  toLinearMap := comparisonMap f g
  norm_map' x := by
    change ‖comparisonMap f g x‖ = ‖x‖
    let V := shiftSpace f g
    rw [← g.norm_map (comparisonMap f g x), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      comparisonMap_value]
    have h : ⟪g (f (V.starProjection x)), (Vᗮ).starProjection x⟫_ℝ = 0 :=
      (V.mem_orthogonal _).mp (Submodule.starProjection_apply_mem _ x) _
        (shiftSpace_invariant f g (Submodule.starProjection_apply_mem _ x))
    have hp :
        ‖g (f (V.starProjection x)) + (Vᗮ).starProjection x‖ ^ 2 =
          ‖g (f (V.starProjection x))‖ ^ 2 + ‖(Vᗮ).starProjection x‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
    rw [hp, g.norm_map, f.norm_map]
    exact (V.norm_sq_eq_add_norm_sq_starProjection x).symm

private theorem comparisonMap_of_mem (x : H) (hx : x ∈ shiftSpace f g) :
    comparisonIsometry f g x = f x := by
  apply g.injective
  change g (comparisonMap f g x) = g (f x)
  rw [comparisonMap_value, Submodule.starProjection_eq_self_iff.mpr hx,
    Submodule.starProjection_orthogonal_apply_eq_zero hx, add_zero]

private theorem comparisonMap_of_orthogonal (x : H) (hx : x ∈ (shiftSpace f g)ᗮ) :
    g (comparisonIsometry f g x) = x := by
  change g (comparisonMap f g x) = x
  rw [comparisonMap_value, (Submodule.starProjection_apply_eq_zero_iff _).mpr hx,
    Submodule.starProjection_eq_self_iff.mpr hx, map_zero, map_zero, zero_add]

private theorem comparison_orthogonal_eq_zero (y : K)
    (hy : y ∈ (LinearMap.range (comparisonIsometry f g).toLinearMap)ᗮ) : y = 0 := by
  let V := shiftSpace f g
  have hV : g y ∈ V := by
    have h : g y ∈ Vᗮᗮ := by
      apply (Vᗮ.mem_orthogonal _).mpr
      intro x hx
      have hi := (Submodule.mem_orthogonal _ _).mp hy (comparisonIsometry f g x) ⟨x, rfl⟩
      rw [← g.inner_map_map, comparisonMap_of_orthogonal f g x hx] at hi
      exact hi
    rwa [V.orthogonal_orthogonal] at h
  have hV' : g y ∈ Vᗮ := by
    have h : (⨆ n, shiftedComplement f g n) ≤ (ℝ ∙ g y)ᗮ := by
      refine iSup_le fun n x ⟨z, hz, hx⟩ => ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      cases n with
      | zero =>
        change z = x at hx
        rw [← hx]
        exact (Submodule.mem_orthogonal' _ _).mp hz (g y) ⟨y, rfl⟩
      | succ n =>
        have h0 := mem_shiftSpace f g n hz
        have hi := (Submodule.mem_orthogonal _ _).mp hy (f (shiftPower f g n z))
          ⟨shiftPower f g n z, comparisonMap_of_mem f g _ h0⟩
        rw [← g.inner_map_map] at hi
        rwa [← hx]
    have hh := Submodule.topologicalClosure_minimal _ h (Submodule.isClosed_orthogonal _)
    exact (V.mem_orthogonal _).mpr fun x hx =>
      (Submodule.mem_orthogonal' _ _).mp (hh hx) (g y) (Submodule.mem_span_singleton_self _)
  have hn := (V.mem_orthogonal _).mp hV' (g y) hV
  exact g.injective (by simpa only [inner_self_eq_zero, map_zero] using hn)

private theorem comparison_surjective : Surjective (comparisonIsometry f g) := by
  let R := LinearMap.range (comparisonIsometry f g).toLinearMap
  have hR : IsClosed (R : Set K) :=
    (comparisonIsometry f g).isometry.isUniformInducing.isComplete_range.isClosed
  have hb : Rᗮ = ⊥ := le_antisymm (fun y hy =>
    (Submodule.mem_bot (R := ℝ)).mpr (comparison_orthogonal_eq_zero f g y hy)) bot_le
  have ht := (R.topologicalClosure_eq_top_iff).mpr hb
  rw [hR.submodule_topologicalClosure_eq] at ht
  exact LinearMap.range_eq_top.mp ht

/-- Two real Hilbert spaces with isometric embeddings in both directions
are identified by an onto isometry defined from the orthogonal shift decomposition. -/
def orthogonalComparison : H ≃ₗᵢ[ℝ] K :=
  LinearIsometryEquiv.ofSurjective (comparisonIsometry f g) (comparison_surjective f g)


omit [CompleteSpace H] [CompleteSpace K] in
private theorem inverse_intertwines (A : H ≃ₗᵢ[ℝ] H) (B : K ≃ₗᵢ[ℝ] K)
    {j : H →ₗᵢ[ℝ] K} (hj : ∀ x, j (A x) = B (j x)) (x : H) :
    j (A.symm x) = B.symm (j x) := by
  apply B.injective
  rw [← hj, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem shiftPower_intertwines (A : H ≃ₗᵢ[ℝ] H) (B : K ≃ₗᵢ[ℝ] K)
    (hf : ∀ x, f (A x) = B (f x)) (hg : ∀ y, g (B y) = A (g y))
    (n : ℕ) (x : H) : shiftPower f g n (A x) = A (shiftPower f g n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change g (f (shiftPower f g n (A x))) = A (g (f (shiftPower f g n x)))
    rw [ih, hf, hg]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem shiftSpace_symmetry (A : H ≃ₗᵢ[ℝ] H) (B : K ≃ₗᵢ[ℝ] K)
    (hf : ∀ x, f (A x) = B (f x)) (hg : ∀ y, g (B y) = A (g y))
    {x : H} (hx : x ∈ shiftSpace f g) : A x ∈ shiftSpace f g := by
  have hc {y : H} (hy : y ∈ (embeddingRange g)ᗮ) : A y ∈ (embeddingRange g)ᗮ := by
    apply ((embeddingRange g).mem_orthogonal _).mpr
    rintro w ⟨z, rfl⟩
    change ⟪g z, A y⟫_ℝ = 0
    rw [← LinearIsometryEquiv.apply_symm_apply A (g z), A.inner_map_map]
    exact ((embeddingRange g).mem_orthogonal _).mp hy (A.symm (g z))
      ⟨B.symm z, inverse_intertwines B A hg z⟩
  have hsub : (⨆ n, shiftedComplement f g n) ≤
      (shiftSpace f g).comap A.toLinearEquiv.toLinearMap := by
    refine iSup_le fun n y ⟨z, hz, he⟩ => ?_
    change A y ∈ shiftSpace f g
    rw [← he]
    change A (shiftPower f g n z) ∈ shiftSpace f g
    rw [← shiftPower_intertwines f g A B hf hg]
    exact mem_shiftSpace f g n (hc hz)
  exact Submodule.topologicalClosure_minimal _ hsub
    ((Submodule.isClosed_topologicalClosure _).preimage A.continuous) hx

/-- The comparison intertwines every pair of common real orthogonal actions
that both supplied embeddings intertwine. -/
theorem orthogonalComparison_intertwines
    (A : H ≃ₗᵢ[ℝ] H) (B : K ≃ₗᵢ[ℝ] K)
    (hf : ∀ x, f (A x) = B (f x)) (hg : ∀ y, g (B y) = A (g y)) (x : H) :
    orthogonalComparison f g (A x) = B (orthogonalComparison f g x) := by
  let V := shiftSpace f g
  have hi {z : H} (hz : z ∈ Vᗮ) : A z ∈ Vᗮ := by
    apply (V.mem_orthogonal _).mpr
    intro w hw
    rw [← LinearIsometryEquiv.apply_symm_apply A w, A.inner_map_map]
    exact (V.mem_orthogonal _).mp hz (A.symm w)
      (shiftSpace_symmetry f g A.symm B.symm
        (inverse_intertwines A B hf) (inverse_intertwines B A hg) hw)
  have hp : V.starProjection (A x) = A (V.starProjection x) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
      (shiftSpace_symmetry f g A B hf hg (Submodule.starProjection_apply_mem V x))
    rw [← map_sub]
    exact hi (V.sub_starProjection_mem_orthogonal x)
  have hq : (Vᗮ).starProjection (A x) = A ((Vᗮ).starProjection x) := by
    rw [V.starProjection_orthogonal_val, V.starProjection_orthogonal_val, hp, map_sub]
  apply g.injective
  change g (comparisonMap f g (A x)) = g (B (comparisonMap f g x))
  rw [hg, comparisonMap_value, comparisonMap_value, map_add]
  change g (f (V.starProjection (A x))) + (Vᗮ).starProjection (A x) =
    A (g (f (V.starProjection x))) + A ((Vᗮ).starProjection x)
  rw [hp, hq, hf, hg]

end QG.Scalar.Scattering.AnnularFrame
