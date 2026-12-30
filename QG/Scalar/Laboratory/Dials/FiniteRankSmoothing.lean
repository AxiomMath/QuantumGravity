import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Bounded finite-rank smoothing with exact finite-dimensional moments. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem dense_submodule_lifts_finite_moments
    (G L : Submodule ℂ E) [FiniteDimensional ℂ L] (hG : Dense (G : Set E)) :
    ∃ J : L →L[ℂ] E, (∀ y, J y ∈ G) ∧
      ∀ y, L.orthogonalProjectionOnto (J y) = y := by
  let C := L.orthogonalProjectionOnto
  let F := C.toLinearMap.comp G.subtype
  have hDense : DenseRange F := by
    intro y
    have hy := mem_closure_image C.continuous.continuousAt (hG (y : E))
    have hy' : C (y : E) = y := L.orthogonalProjectionOnto_mem_subspace_eq_self y
    rw [hy'] at hy
    apply closure_mono _ hy
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hSurj : Function.Surjective F := by
    intro y
    have hy := hDense y
    change y ∈ closure (LinearMap.range F : Set L) at hy
    rw [(LinearMap.range F).closed_of_finiteDimensional.closure_eq] at hy
    exact hy
  obtain ⟨j, hj⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hSurj)
  refine ⟨G.subtypeL.comp (j.toContinuousLinearMap), fun y => (j y).property, ?_⟩
  intro y
  exact DFunLike.congr_fun hj y

/-- A directed family of finite-rank smoothers into a dense linear core.
All the moments against a fixed finite list are exact. The family is
uniformly bounded in operator norm and converges strongly to the identity. -/
theorem exists_finiteRank_smoothers (G : Submodule ℂ E) (hG : Dense (G : Set E))
    {ι : Type*} [Finite ι] (e : ι → E) :
    ∃ (C : ℝ) (M : Finset G → E →L[ℂ] E),
      (∀ s, ‖M s‖ ≤ C) ∧
      (∀ s, Module.Finite ℂ (LinearMap.range (M s).toLinearMap)) ∧
      (∀ s v, M s v ∈ G) ∧
      (∀ s i v, ⟪e i, M s v⟫_ℂ = ⟪e i, v⟫_ℂ) ∧
      ∀ v, Tendsto (fun s => M s v) atTop (𝓝 v) := by
  classical
  let L := Submodule.span ℂ (range e)
  let : FiniteDimensional ℂ L := Module.Finite.span_of_finite ℂ (finite_range e)
  let C := L.orthogonalProjectionOnto
  obtain ⟨J, hJG, hCJ⟩ := dense_submodule_lifts_finite_moments G L hG
  let V (s : Finset G) := Submodule.span ℂ (Subtype.val '' (s : Set G))
  have finiteV (s : Finset G) : FiniteDimensional ℂ (V s) :=
    Module.Finite.span_of_finite ℂ (s.finite_toSet.image _)
  have hVG (s : Finset G) : V s ≤ G :=
    Submodule.span_le.mpr (by rintro _ ⟨v, _, rfl⟩; exact v.property)
  let P (s : Finset G) : E →L[ℂ] E :=
    let := finiteV s
    (V s).starProjection
  let R (s : Finset G) : E →L[ℂ] E :=
    letI := finiteV s
    (V s)ᗮ.starProjection
  have hR (s : Finset G) (v : E) : R s v = v - P s v := by
    let := finiteV s
    exact congrArg (fun A : E →L[ℂ] E => A v) (V s).starProjection_orthogonal
  let M (s : Finset G) : E →L[ℂ] E := P s + J.comp (C.comp (R s))
  have hM (s : Finset G) (v : E) : M s v = P s v + J (C (R s v)) := rfl
  have hPv (s : Finset G) (v : E) : P s v ∈ V s := by
    let := finiteV s
    exact (V s).starProjection_apply_mem v
  have hC (s : Finset G) (v : E) : C (M s v) = C v := by
    rw [hM, map_add, hCJ, hR, map_sub]
    abel
  refine ⟨1 + ‖J‖, M, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    let := finiteV s
    have hCR : ‖C.comp (R s)‖ ≤ 1 := by
      apply (C.opNorm_comp_le (R s)).trans
      exact (mul_le_of_le_one_left (norm_nonneg _) L.orthogonalProjectionOnto_norm_le).trans
        ((V s)ᗮ.starProjection_norm_le)
    exact (norm_add_le _ _).trans
      (add_le_add (V s).starProjection_norm_le
        ((J.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) hCR)))
  · intro s
    let := finiteV s
    let W := V s ⊔ LinearMap.range J.toLinearMap
    let : Module.Finite ℂ W := Submodule.finite_sup _ _
    have hW : LinearMap.range (M s).toLinearMap ≤ W := by
      rintro _ ⟨v, rfl⟩
      change M s v ∈ W
      rw [hM]
      exact W.add_mem ((le_sup_left : V s ≤ W) (hPv s v))
        ((le_sup_right : LinearMap.range J.toLinearMap ≤ W) ⟨_, rfl⟩)
    exact Module.Finite.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  · intro s v
    rw [hM]
    exact G.add_mem (hVG s (hPv s v)) (hJG _)
  · intro s i v
    have he : e i ∈ L := Submodule.subset_span (mem_range_self i)
    have hEq (w : E) : ⟪(⟨e i, he⟩ : L), C w⟫_ℂ = ⟪e i, w⟫_ℂ :=
      L.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
    rw [← hEq, hC, hEq]
  · intro v
    have hP : Tendsto (fun s => P s v) atTop (𝓝 v) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp (hG v) ε hε
      let y : G := ⟨w, hw⟩
      filter_upwards [eventually_ge_atTop ({y} : Finset G)] with s hs
      let := finiteV s
      have hwV : w ∈ V s := Submodule.subset_span
        ⟨y, hs (Finset.mem_singleton_self y), rfl⟩
      rw [dist_eq_norm] at hdist
      rw [dist_comm, dist_eq_norm]
      rw [(V s).starProjection_minimal]
      exact (ciInf_le ⟨0, fun _ ⟨z, hz⟩ => hz ▸ norm_nonneg _⟩ (⟨w, hwV⟩ : V s)).trans_lt hdist
    have hRv : Tendsto (fun s => R s v) atTop (𝓝 0) := by
      simpa only [hR, sub_self] using (tendsto_const_nhds (x := v)).sub hP
    have hCorrection : Tendsto (fun s => J (C (R s v))) atTop (𝓝 0) := by
      change Tendsto ((J.comp C) ∘ fun s => R s v) atTop (𝓝 0)
      simpa only [map_zero] using
        (J.comp C).continuous.continuousAt.tendsto.comp hRv
    simpa only [hM, add_zero] using hP.add hCorrection

end QG.Scalar.Laboratory
