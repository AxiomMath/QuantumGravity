import QG.Scalar.Scattering.Reserves.MeasurableRealBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The partial isometry from matching two orthonormal families of real columns. -/

noncomputable section
open Set InnerProductSpace
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*}

private def realSynthesis {u : ι → H} (hu : Orthonormal ℝ u) :
    lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] H := hu.orthogonalFamily.linearIsometry

private theorem realSynthesis_apply {u : ι → H} (hu : Orthonormal ℝ u)
    (x : lp (fun _ : ι => ℝ) 2) :
    realSynthesis hu x = ∑' i, x i • u i := rfl

private theorem realSynthesis_range {u : ι → H} (hu : Orthonormal ℝ u) :
    (realSynthesis hu).toLinearMap.range = (Submodule.span ℝ (Set.range u)).topologicalClosure := by
  rw [realSynthesis, OrthogonalFamily.range_linearIsometry]
  congr 1
  simp [← LinearMap.span_singleton_eq_range, ← Submodule.span_iUnion]

private theorem realSynthesis_adjoint_apply {u : ι → H} (hu : Orthonormal ℝ u)
    (x : H) (i : ι) : (realSynthesis hu).toContinuousLinearMap.adjoint x i = ⟪u i,x⟫_ℝ := by
  have h := (realSynthesis hu).toContinuousLinearMap.adjoint_inner_right (lp.single 2 i 1) x
  rw [lp.inner_single_left] at h
  simpa [realSynthesis] using h

private theorem realSynthesis_final {u : ι → H} (hu : Orthonormal ℝ u) :
    let K := (Submodule.span ℝ (Set.range u)).topologicalClosure
    (realSynthesis hu).toContinuousLinearMap ∘L (realSynthesis hu).toContinuousLinearMap.adjoint =
      K.starProjection := by
  let K := (Submodule.span ℝ (Set.range u)).topologicalClosure
  let S := (realSynthesis hu).toContinuousLinearMap
  have hs : S.adjoint ∘L S = 1 := (realSynthesis hu).adjoint_comp_self
  have hr : S.range = K := realSynthesis_range hu
  change S ∘L S.adjoint = K.starProjection
  ext x
  have hmem (v : lp (fun _ : ι => ℝ) 2) : S v ∈ K := by rw [← hr]; exact ⟨v, rfl⟩
  change S (S.adjoint x) = K.starProjection x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (hmem _)
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [← hr] at hy
  rcases hy with ⟨f, rfl⟩
  change ⟪S f, x - S (S.adjoint x)⟫_ℝ = 0
  rw [inner_sub_right, ← S.adjoint_inner_right, ← S.adjoint_inner_right]
  have he : S.adjoint (S (S.adjoint x)) = S.adjoint x := DFunLike.congr_fun hs (S.adjoint x)
  rw [he, sub_self]

/-- Match two orthonormal families on a common index set. -/
def realColumnMap {u v : ι → H} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) : H →L[ℝ] H :=
  (realSynthesis hv).toContinuousLinearMap ∘L (realSynthesis hu).toContinuousLinearMap.adjoint

theorem realColumnMap_apply {u v : ι → H} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (x : H) :
    realColumnMap hu hv x = ∑' i, ⟪u i,x⟫_ℝ • v i := by
  simp only [realColumnMap, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    realSynthesis_apply, realSynthesis_adjoint_apply]

theorem realColumnMap_adjoint {u v : ι → H} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    (realColumnMap hu hv).adjoint = realColumnMap hv hu := by
  simp [realColumnMap]

theorem realColumnMap_initial {u v : ι → H} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    let K := (Submodule.span ℝ (Set.range u)).topologicalClosure
    (realColumnMap hu hv).adjoint * realColumnMap hu hv = K.starProjection := by
  rw [realColumnMap_adjoint, realColumnMap, realColumnMap, ContinuousLinearMap.mul_def]
  let A := (realSynthesis hu).toContinuousLinearMap
  let B := (realSynthesis hv).toContinuousLinearMap
  change (A ∘L B.adjoint) ∘L (B ∘L A.adjoint) = _
  calc
    _ = A ∘L ((B.adjoint ∘L B) ∘L A.adjoint) := by simp [ContinuousLinearMap.comp_assoc]
    _ = A ∘L A.adjoint := by
      rw [(realSynthesis hv).adjoint_comp_self]
      simp [ContinuousLinearMap.one_def]
    _ = _ := realSynthesis_final hu

theorem realColumnMap_final {u v : ι → H} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    let K := (Submodule.span ℝ (Set.range v)).topologicalClosure
    realColumnMap hu hv * (realColumnMap hu hv).adjoint = K.starProjection := by
  simpa [realColumnMap_adjoint] using realColumnMap_initial hv hu

theorem realColumnMap_range {u v : ι → H} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    (realColumnMap hu hv).range = (Submodule.span ℝ (Set.range v)).topologicalClosure := by
  rw [← realSynthesis_range hv]
  let A := (realSynthesis hu).toContinuousLinearMap
  let B := (realSynthesis hv).toContinuousLinearMap
  have ha : A.adjoint ∘L A = 1 := (realSynthesis hu).adjoint_comp_self
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨A.adjoint x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨A x, ?_⟩
    change B (A.adjoint (A x)) = B x
    rw [show A.adjoint (A x) = x from DFunLike.congr_fun ha x]

/-- Match the occupied columns of a possibly zero-padded list to the
corresponding columns of a full orthonormal list. -/
def realPaddedColumnMap {u v : ℕ → H}
    (hu : Orthonormal ℝ (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal ℝ v) :
    H →L[ℝ] H :=
  realColumnMap hu (hv.comp _ Subtype.val_injective)

theorem realPaddedColumnMap_apply {u v : ℕ → H}
    (hu : Orthonormal ℝ (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal ℝ v) (x : H) :
    realPaddedColumnMap hu hv x = ∑' i, ⟪u i, x⟫_ℝ • v i := by
  rw [realPaddedColumnMap, realColumnMap_apply]
  refine tsum_subtype_eq_of_support_subset (f := fun i => ⟪u i,x⟫_ℝ • v i)
    (s := {i | u i ≠ 0}) ?_
  intro i hi
  contrapose! hi
  exact by simp [show u i = 0 from not_ne_iff.mp hi]

theorem realPaddedColumnMap_adjoint_apply {u v : ℕ → H}
    (hu : Orthonormal ℝ (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal ℝ v) (x : H) :
    (realPaddedColumnMap hu hv).adjoint x = ∑' i, ⟪v i, x⟫_ℝ • u i := by
  rw [realPaddedColumnMap, realColumnMap_adjoint, realColumnMap_apply]
  refine tsum_subtype_eq_of_support_subset (f := fun i => ⟪v i,x⟫_ℝ • u i)
    (s := {i | u i ≠ 0}) ?_
  intro i hi
  contrapose! hi
  exact by simp [show u i = 0 from not_ne_iff.mp hi]

theorem realPaddedColumnMap_initial {u v : ℕ → H}
    (hu : Orthonormal ℝ (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal ℝ v) :
    let K := (Submodule.span ℝ (Set.range u)).topologicalClosure
    (realPaddedColumnMap hu hv).adjoint * realPaddedColumnMap hu hv = K.starProjection := by
  rw [realPaddedColumnMap, realColumnMap_initial]
  congr 2
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases h : u i = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

theorem realPaddedColumnMap_range_le {u v : ℕ → H}
    (hu : Orthonormal ℝ (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal ℝ v)
    {K : Submodule ℝ H} (hK : IsClosed (K : Set H)) (h : ∀ i, v i ∈ K) :
    (realPaddedColumnMap hu hv).range ≤ K := by
  rw [realPaddedColumnMap, realColumnMap_range]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (fun _ ⟨i, hi⟩ =>
    hi ▸ h i)) hK

theorem realPaddedColumnMap_final {u v : ℕ → H}
    (hu : Orthonormal ℝ (fun i : {i // u i ≠ 0} => u i)) (hv : Orthonormal ℝ v) :
    let K := (Submodule.span ℝ (Set.range (v ∘ (Subtype.val : {i // u i ≠ 0} → ℕ)))).topologicalClosure
    realPaddedColumnMap hu hv * (realPaddedColumnMap hu hv).adjoint = K.starProjection :=
  realColumnMap_final hu (hv.comp _ Subtype.val_injective)

variable {A : Type*} [MeasurableSpace A] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

theorem measurable_realColumnMap_apply {u v : A → ℕ → H}
    (hu : ∀ a, Orthonormal ℝ (u a)) (hv : ∀ a, Orthonormal ℝ (v a))
    (hU : ∀ i, Measurable (fun a => u a i)) (hV : ∀ i, Measurable (fun a => v a i))
    {x : A → H} (hx : Measurable x) :
    Measurable (fun a => realColumnMap (hu a) (hv a) (x a)) := by
  simp_rw [realColumnMap_apply]
  exact Measurable.tsum fun i => ((hU i).inner hx).smul (hV i)

theorem measurable_realColumnMap_adjoint_apply {u v : A → ℕ → H}
    (hu : ∀ a, Orthonormal ℝ (u a)) (hv : ∀ a, Orthonormal ℝ (v a))
    (hU : ∀ i, Measurable (fun a => u a i)) (hV : ∀ i, Measurable (fun a => v a i))
    {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (realColumnMap (hu a) (hv a)).adjoint (x a)) := by
  simp_rw [realColumnMap_adjoint]
  exact measurable_realColumnMap_apply hv hu hV hU hx

theorem measurable_realPaddedColumnMap_apply {u v : A → ℕ → H}
    (hu : ∀ a, Orthonormal ℝ (fun i : {i // u a i ≠ 0} => u a i))
    (hv : ∀ a, Orthonormal ℝ (v a))
    (hU : ∀ i, Measurable (fun a => u a i)) (hV : ∀ i, Measurable (fun a => v a i))
    {x : A → H} (hx : Measurable x) :
    Measurable (fun a => realPaddedColumnMap (hu a) (hv a) (x a)) := by
  simp_rw [realPaddedColumnMap_apply]
  exact Measurable.tsum fun i => ((hU i).inner hx).smul (hV i)

theorem measurable_realPaddedColumnMap_adjoint_apply {u v : A → ℕ → H}
    (hu : ∀ a, Orthonormal ℝ (fun i : {i // u a i ≠ 0} => u a i))
    (hv : ∀ a, Orthonormal ℝ (v a))
    (hU : ∀ i, Measurable (fun a => u a i)) (hV : ∀ i, Measurable (fun a => v a i))
    {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (realPaddedColumnMap (hu a) (hv a)).adjoint (x a)) := by
  simp_rw [realPaddedColumnMap_adjoint_apply]
  exact Measurable.tsum fun i => ((hV i).inner hx).smul (hU i)

end QG.Scalar.Scattering
