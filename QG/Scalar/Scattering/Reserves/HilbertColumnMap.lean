import QG.Scalar.Scattering.Reserves.MeasurableHilbertBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The partial isometry from matching two orthonormal families of Hilbert columns. -/

noncomputable section
open Set InnerProductSpace
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering

variable {𝕜 : Type*} [RCLike 𝕜]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {ι : Type*}

private def hilbertSynthesis {u : ι → H} (hu : Orthonormal 𝕜 u) :
    lp (fun _ : ι => 𝕜) 2 →ₗᵢ[𝕜] H := hu.orthogonalFamily.linearIsometry

private theorem hilbertSynthesis_apply {u : ι → H} (hu : Orthonormal 𝕜 u)
    (x : lp (fun _ : ι => 𝕜) 2) :
    hilbertSynthesis hu x = ∑' i, x i • u i := rfl

private theorem hilbertSynthesis_range {u : ι → H} (hu : Orthonormal 𝕜 u) :
    (hilbertSynthesis hu).toLinearMap.range = (Submodule.span 𝕜 (Set.range u)).topologicalClosure := by
  rw [hilbertSynthesis, OrthogonalFamily.range_linearIsometry]
  congr 1
  simp [← LinearMap.span_singleton_eq_range, ← Submodule.span_iUnion]

private theorem hilbertSynthesis_adjoint_apply {u : ι → H} (hu : Orthonormal 𝕜 u)
    (x : H) (i : ι) : (hilbertSynthesis hu).toContinuousLinearMap.adjoint x i = ⟪u i,x⟫_𝕜 := by
  have h := (hilbertSynthesis hu).toContinuousLinearMap.adjoint_inner_right (lp.single 2 i 1) x
  rw [lp.inner_single_left] at h
  simpa [hilbertSynthesis] using h

private theorem hilbertSynthesis_final {u : ι → H} (hu : Orthonormal 𝕜 u) :
    let K := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
    (hilbertSynthesis hu).toContinuousLinearMap ∘L (hilbertSynthesis hu).toContinuousLinearMap.adjoint =
      K.starProjection := by
  let K := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  let S := (hilbertSynthesis hu).toContinuousLinearMap
  have hs : S.adjoint ∘L S = 1 := (hilbertSynthesis hu).adjoint_comp_self
  have hr : S.range = K := hilbertSynthesis_range hu
  change S ∘L S.adjoint = K.starProjection
  ext x
  have hmem (v : lp (fun _ : ι => 𝕜) 2) : S v ∈ K := by rw [← hr]; exact ⟨v, rfl⟩
  change S (S.adjoint x) = K.starProjection x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (hmem _)
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [← hr] at hy
  rcases hy with ⟨f, rfl⟩
  change ⟪S f, x - S (S.adjoint x)⟫_𝕜 = 0
  rw [inner_sub_right, ← S.adjoint_inner_right, ← S.adjoint_inner_right]
  have he : S.adjoint (S (S.adjoint x)) = S.adjoint x := DFunLike.congr_fun hs (S.adjoint x)
  rw [he, sub_self]

/-- Match two orthonormal families on a common index set. -/
def hilbertColumnMap {u v : ι → H} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) : H →L[𝕜] H :=
  (hilbertSynthesis hv).toContinuousLinearMap ∘L (hilbertSynthesis hu).toContinuousLinearMap.adjoint

theorem hilbertColumnMap_apply {u v : ι → H} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (x : H) :
    hilbertColumnMap hu hv x = ∑' i, ⟪u i,x⟫_𝕜 • v i := by
  simp only [hilbertColumnMap, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    hilbertSynthesis_apply, hilbertSynthesis_adjoint_apply]

theorem hilbertColumnMap_adjoint {u v : ι → H} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    (hilbertColumnMap hu hv).adjoint = hilbertColumnMap hv hu := by
  simp [hilbertColumnMap]

theorem hilbertColumnMap_initial {u v : ι → H} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    let K := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
    (hilbertColumnMap hu hv).adjoint * hilbertColumnMap hu hv = K.starProjection := by
  rw [hilbertColumnMap_adjoint, hilbertColumnMap, hilbertColumnMap, ContinuousLinearMap.mul_def]
  let A := (hilbertSynthesis hu).toContinuousLinearMap
  let B := (hilbertSynthesis hv).toContinuousLinearMap
  change (A ∘L B.adjoint) ∘L (B ∘L A.adjoint) = _
  calc
    _ = A ∘L ((B.adjoint ∘L B) ∘L A.adjoint) := by simp [ContinuousLinearMap.comp_assoc]
    _ = A ∘L A.adjoint := by
      rw [(hilbertSynthesis hv).adjoint_comp_self]
      simp [ContinuousLinearMap.one_def]
    _ = _ := hilbertSynthesis_final hu

theorem hilbertColumnMap_final {u v : ι → H} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    let K := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
    hilbertColumnMap hu hv * (hilbertColumnMap hu hv).adjoint = K.starProjection := by
  simpa [hilbertColumnMap_adjoint] using hilbertColumnMap_initial hv hu

theorem hilbertColumnMap_range {u v : ι → H} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    (hilbertColumnMap hu hv).range = (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  rw [← hilbertSynthesis_range hv]
  let A := (hilbertSynthesis hu).toContinuousLinearMap
  let B := (hilbertSynthesis hv).toContinuousLinearMap
  have ha : A.adjoint ∘L A = 1 := (hilbertSynthesis hu).adjoint_comp_self
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨A.adjoint x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨A x, ?_⟩
    change B (A.adjoint (A x)) = B x
    rw [show A.adjoint (A x) = x from DFunLike.congr_fun ha x]

/-- Match the occupied columns of a possibly zero-padded list to the
corresponding columns of a full orthonormal list. -/
def hilbertPaddedColumnMap {u v : ℕ → H}
    (hu : Orthonormal 𝕜 (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal 𝕜 v) :
    H →L[𝕜] H :=
  hilbertColumnMap hu (hv.comp _ Subtype.val_injective)

theorem hilbertPaddedColumnMap_apply {u v : ℕ → H}
    (hu : Orthonormal 𝕜 (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal 𝕜 v) (x : H) :
    hilbertPaddedColumnMap hu hv x = ∑' i, ⟪u i, x⟫_𝕜 • v i := by
  rw [hilbertPaddedColumnMap, hilbertColumnMap_apply]
  refine tsum_subtype_eq_of_support_subset (f := fun i => ⟪u i,x⟫_𝕜 • v i)
    (s := {i | u i ≠ 0}) ?_
  intro i hi
  contrapose! hi
  exact by simp [show u i = 0 from not_ne_iff.mp hi]

theorem hilbertPaddedColumnMap_adjoint_apply {u v : ℕ → H}
    (hu : Orthonormal 𝕜 (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal 𝕜 v) (x : H) :
    (hilbertPaddedColumnMap hu hv).adjoint x = ∑' i, ⟪v i, x⟫_𝕜 • u i := by
  rw [hilbertPaddedColumnMap, hilbertColumnMap_adjoint, hilbertColumnMap_apply]
  refine tsum_subtype_eq_of_support_subset (f := fun i => ⟪v i,x⟫_𝕜 • u i)
    (s := {i | u i ≠ 0}) ?_
  intro i hi
  contrapose! hi
  exact by simp [show u i = 0 from not_ne_iff.mp hi]

theorem hilbertPaddedColumnMap_initial {u v : ℕ → H}
    (hu : Orthonormal 𝕜 (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal 𝕜 v) :
    let K := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
    (hilbertPaddedColumnMap hu hv).adjoint * hilbertPaddedColumnMap hu hv = K.starProjection := by
  rw [hilbertPaddedColumnMap, hilbertColumnMap_initial]
  congr 2
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases h : u i = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

theorem hilbertPaddedColumnMap_range_le {u v : ℕ → H}
    (hu : Orthonormal 𝕜 (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal 𝕜 v)
    {K : Submodule 𝕜 H} (hK : IsClosed (K : Set H)) (h : ∀ i, v i ∈ K) :
    (hilbertPaddedColumnMap hu hv).range ≤ K := by
  rw [hilbertPaddedColumnMap, hilbertColumnMap_range]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (fun _ ⟨i, hi⟩ =>
    hi ▸ h i)) hK

theorem hilbertPaddedColumnMap_final {u v : ℕ → H}
    (hu : Orthonormal 𝕜 (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal 𝕜 v) :
    let K := (Submodule.span 𝕜 (Set.range (v ∘ (Subtype.val : {i // u i ≠ 0} → ℕ)))).topologicalClosure
    hilbertPaddedColumnMap hu hv * (hilbertPaddedColumnMap hu hv).adjoint = K.starProjection :=
  hilbertColumnMap_final hu (hv.comp _ Subtype.val_injective)

variable {A : Type*} [MeasurableSpace A] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

theorem measurable_hilbertColumnMap_apply {u v : A → ℕ → H}
    (hu : ∀ a, Orthonormal 𝕜 (u a)) (hv : ∀ a, Orthonormal 𝕜 (v a))
    (hU : ∀ i, Measurable (fun a => u a i)) (hV : ∀ i, Measurable (fun a => v a i))
    {x : A → H} (hx : Measurable x) :
    Measurable (fun a => hilbertColumnMap (hu a) (hv a) (x a)) := by
  simp_rw [hilbertColumnMap_apply]
  exact Measurable.tsum fun i => ((hU i).inner hx).smul (hV i)

theorem measurable_hilbertColumnMap_adjoint_apply {u v : A → ℕ → H}
    (hu : ∀ a, Orthonormal 𝕜 (u a)) (hv : ∀ a, Orthonormal 𝕜 (v a))
    (hU : ∀ i, Measurable (fun a => u a i)) (hV : ∀ i, Measurable (fun a => v a i))
    {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (hilbertColumnMap (hu a) (hv a)).adjoint (x a)) := by
  simp_rw [hilbertColumnMap_adjoint]
  exact measurable_hilbertColumnMap_apply hv hu hV hU hx

theorem measurable_hilbertPaddedColumnMap_apply {u v : A → ℕ → H}
    (hu : ∀ a, Orthonormal 𝕜 (fun i : {i // u a i ≠ 0} => u a i))
    (hv : ∀ a, Orthonormal 𝕜 (v a))
    (hU : ∀ i, Measurable (fun a => u a i)) (hV : ∀ i, Measurable (fun a => v a i))
    {x : A → H} (hx : Measurable x) :
    Measurable (fun a => hilbertPaddedColumnMap (hu a) (hv a) (x a)) := by
  simp_rw [hilbertPaddedColumnMap_apply]
  exact Measurable.tsum fun i => ((hU i).inner hx).smul (hV i)

theorem measurable_hilbertPaddedColumnMap_adjoint_apply {u v : A → ℕ → H}
    (hu : ∀ a, Orthonormal 𝕜 (fun i : {i // u a i ≠ 0} => u a i))
    (hv : ∀ a, Orthonormal 𝕜 (v a))
    (hU : ∀ i, Measurable (fun a => u a i)) (hV : ∀ i, Measurable (fun a => v a i))
    {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (hilbertPaddedColumnMap (hu a) (hv a)).adjoint (x a)) := by
  simp_rw [hilbertPaddedColumnMap_adjoint_apply]
  exact Measurable.tsum fun i => ((hV i).inner hx).smul (hU i)

end QG.Scalar.Scattering
