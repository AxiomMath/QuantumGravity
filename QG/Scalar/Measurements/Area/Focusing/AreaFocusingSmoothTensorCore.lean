import QG.Scalar.Measurements.Area.Focusing.AreaFocusingTensorProjection

/-! Smooth projected fields are dense in the canonical focusing tensor space. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private TensorEntries from QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval
open private projectedTensorMap focusingTensorProjectLp_toLp smoothTensorProjection
  smoothTensorProjection_smooth smoothTensorProjection_match from QG.Scalar.Measurements.Area.Focusing.AreaFocusingTensorProjection

local instance focusingSmoothCoreSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance focusingSmoothCoreCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private def restrictSmoothTensor (u : Space3 → TensorEntries)
    (hu : ContDiff ℝ ∞ u) : C(Angle,TensorEntries) :=
  ⟨fun n => u n.val,hu.continuous.comp continuous_subtype_val⟩

private def smoothTensorToLp (u : Space3 → TensorEntries)
    (hu : ContDiff ℝ ∞ u) : Lp TensorEntries 2 solid :=
  ContinuousMap.toLp 2 solid ℝ (restrictSmoothTensor u hu)

private def smoothTensorLpSubspace : Submodule ℝ (Lp TensorEntries 2 solid) where
  carrier := {z | ∃ u : Space3 → TensorEntries, ∃ hu : ContDiff ℝ ∞ u,
    z = smoothTensorToLp u hu}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiff_const,?_⟩
    exact (map_zero (ContinuousMap.toLp 2 solid ℝ)).symm
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u+v,hu.add hv,?_⟩
    exact (map_add (ContinuousMap.toLp 2 solid ℝ) (restrictSmoothTensor u hu)
      (restrictSmoothTensor v hv)).symm
  smul_mem' := by
    rintro r _ ⟨u,hu,rfl⟩
    refine ⟨r • u,hu.const_smul r,?_⟩
    exact (map_smul (ContinuousMap.toLp 2 solid ℝ) r (restrictSmoothTensor u hu)).symm

private def tensorInsert (i : Axis × Axis) : ℝ →L[ℝ] TensorEntries :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)

private def tensorInsertLp (i : Axis × Axis) : Lp ℝ 2 solid →L[ℝ] Lp TensorEntries 2 solid :=
  (tensorInsert i).compLpL 2 solid

private theorem tensorInsertLp_solidHarmonic_mem (i : Axis × Axis) (j : SolidHarmonicIndex) :
    tensorInsertLp i (solidHarmonicLp j) ∈ smoothTensorLpSubspace := by
  let u : Space3 → TensorEntries := fun x => tensorInsert i (modes.Y j.1 j.2 x)
  have hu : ContDiff ℝ ∞ u :=
    (tensorInsert i).contDiff.comp (contDiff_infty.mpr (fun n => modes.smooth j.1 j.2 n))
  refine ⟨u,hu,?_⟩
  apply Lp.ext
  filter_upwards [(tensorInsert i).coeFn_compLpL (p := 2) (μ := solid) (solidHarmonicLp j),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid (solidHarmonic j),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid (restrictSmoothTensor u hu)] with n hI hS hU
  change ((tensorInsert i).compLpL 2 solid (solidHarmonicLp j)) n =
    (ContinuousMap.toLp 2 solid ℝ (restrictSmoothTensor u hu)) n
  rw [hI,hU]
  change tensorInsert i ((ContinuousMap.toLp 2 solid ℝ (solidHarmonic j)) n) = u n.val
  rw [hS]
  rfl

private theorem solidHarmonicLp_mem_of_modes {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Submodule ℝ V) (hClosed : IsClosed (C : Set V)) (L : Lp ℝ 2 solid →L[ℝ] V)
    (hModes : ∀ j, L (solidHarmonicLp j) ∈ C) (z : Lp ℝ 2 solid) : L z ∈ C := by
  have hSub : (Submodule.span ℝ (range solidHarmonicLp)).topologicalClosure ≤
      C.comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (hClosed.preimage L.continuous)
    rintro _ ⟨j,rfl⟩
    exact hModes j
  rw [solidHarmonicLp_dense_span] at hSub
  exact hSub Submodule.mem_top

private theorem tensorLp_sum_coordinates (z : Lp TensorEntries 2 solid) :
    (∑ i : Axis × Axis, tensorInsertLp i ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 solid z)) = z := by
  let v (i : Axis × Axis) : Lp ℝ 2 solid := (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 solid z
  have hv : ∀ᵐ n ∂solid, ∀ i, v i n = z n i :=
    ae_all_iff.mpr fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL (p := 2) (μ := solid) z
  have hi : ∀ᵐ n ∂solid, ∀ i, (tensorInsertLp i (v i)) n = tensorInsert i (v i n) :=
    ae_all_iff.mpr fun i => (tensorInsert i).coeFn_compLpL (p := 2) (μ := solid) (v i)
  apply Lp.ext
  filter_upwards [hv,hi,Lp.coeFn_finsetSum Finset.univ (fun i => tensorInsertLp i (v i))] with n hn hI hS
  change (∑ i : Axis × Axis, tensorInsertLp i (v i)) n = z n
  rw [hS]
  change (∑ i : Axis × Axis, (fun m : Angle => (tensorInsertLp i (v i)) m)) n = z n
  rw [Finset.sum_apply]
  simp_rw [hI,hn]
  ext k
  change (EuclideanSpace.proj (𝕜 := ℝ) k) (∑ i : Axis × Axis, tensorInsert i (z n i)) = z n k
  rw [map_sum]
  classical
  simp [tensorInsert,PiLp.single_apply]

private theorem smoothTensorLpSubspace_dense :
    smoothTensorLpSubspace.topologicalClosure = ⊤ := by
  refine top_unique fun z _ => ?_
  rw [← tensorLp_sum_coordinates z]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact solidHarmonicLp_mem_of_modes _ (Submodule.isClosed_topologicalClosure _) (tensorInsertLp i)
    (fun j => Submodule.le_topologicalClosure _ (tensorInsertLp_solidHarmonic_mem i j)) _

/-- The restriction of a globally smooth Cartesian tensor followed by the
canonical pointwise symmetric tangent trace-free projection. -/
def focusingSmoothProjectedTensor (u : Space3 → TensorEntries)
    (hu : ContDiff ℝ ∞ u) : focusingTensorSubspace :=
  ⟨focusingTensorProjectLp (smoothTensorToLp u hu),focusingTensorProjectLp_mem _⟩

/-- The projected field has a globally smooth Cartesian representative. -/
theorem focusingSmoothProjectedTensor_extension (u : Space3 → TensorEntries) (hu : ContDiff ℝ ∞ u) :
    ∃ v : Space3 → TensorEntries, ContDiff ℝ ∞ v ∧
      (↑(focusingSmoothProjectedTensor u hu : Lp TensorEntries 2 solid) : Angle → TensorEntries)
        =ᵐ[solid] fun n => v n.val := by
  let v (p : Space3) := smoothTensorProjection (p,u p)
  have hv : ContDiff ℝ ∞ v := smoothTensorProjection_smooth.comp (contDiff_id.prodMk hu)
  refine ⟨v,hv,?_⟩
  have hEq : (focusingSmoothProjectedTensor u hu : Lp TensorEntries 2 solid) = smoothTensorToLp v hv := by
    change focusingTensorProjectLp (ContinuousMap.toLp 2 solid ℝ (restrictSmoothTensor u hu)) = _
    rw [focusingTensorProjectLp_toLp]
    unfold smoothTensorToLp
    congr 1
    apply ContinuousMap.ext
    intro n
    exact (smoothTensorProjection_match n (u n.val)).symm
  rw [hEq]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid (restrictSmoothTensor v hv)

/-- Projecting smooth Cartesian fields gives a dense set in the existing
closed tensor subspace with its original solid-angle L² norm. -/
theorem focusingSmoothProjectedTensor_dense :
    Dense {z : focusingTensorSubspace | ∃ u : Space3 → TensorEntries, ∃ hu : ContDiff ℝ ∞ u,
      z = focusingSmoothProjectedTensor u hu} := by
  let P := focusingTensorProjectLp.codRestrict focusingTensorSubspace focusingTensorProjectLp_mem
  intro z
  have hz : (z : Lp TensorEntries 2 solid) ∈ closure (smoothTensorLpSubspace : Set (Lp TensorEntries 2 solid)) := by
    change (z : Lp TensorEntries 2 solid) ∈ smoothTensorLpSubspace.topologicalClosure
    rw [smoothTensorLpSubspace_dense]
    exact Submodule.mem_top
  have him := mem_closure_image (P.continuous.continuousAt (x := (z : Lp TensorEntries 2 solid))) hz
  have hPz : P z.val = z := Subtype.ext (focusingTensorProjectLp_fix z.property)
  rw [hPz] at him
  refine closure_mono ?_ him
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  exact ⟨u,hu,rfl⟩

/-- The tensor parity-span statement reduces to the smooth projected fields
obtained from the original ambient L² space. -/
theorem focusingTensorModeLp_dense_iff_smooth (H : Harmonics) :
    (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure = ⊤ ↔
      ∀ u : Space3 → TensorEntries, ∀ hu : ContDiff ℝ ∞ u,
        focusingSmoothProjectedTensor u hu ∈
          (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure := by
  let C := (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure
  change C = ⊤ ↔ _
  constructor
  · intro h u hu
    change focusingSmoothProjectedTensor u hu ∈ C
    rw [h]
    exact Submodule.mem_top
  · intro h
    refine top_unique ?_
    intro z _
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) (focusingSmoothProjectedTensor_dense z)
    rintro _ ⟨u,hu,rfl⟩
    exact h u hu

/-- Project the field obtained by placing one canonical scalar harmonic in
one ambient Cartesian matrix entry. -/
def focusingProjectedScalarCoordinate (i : Axis × Axis) (j : SolidHarmonicIndex) : focusingTensorSubspace :=
  (focusingTensorProjectLp.codRestrict focusingTensorSubspace focusingTensorProjectLp_mem)
    (tensorInsertLp i (solidHarmonicLp j))

theorem focusingProjectedScalarCoordinate_ae (i : Axis × Axis) (j : SolidHarmonicIndex) :
    (↑(focusingProjectedScalarCoordinate i j : Lp TensorEntries 2 solid) : Angle → TensorEntries)
      =ᵐ[solid] fun n =>
        focusingTensorProjectPoint n (modes.Y j.1 j.2 n.val • EuclideanSpace.single i 1) := by
  change (focusingTensorProjectLp (tensorInsertLp i (solidHarmonicLp j)) : Angle → TensorEntries)
    =ᵐ[solid] _
  filter_upwards [focusingTensorProjectLp_ae (tensorInsertLp i (solidHarmonicLp j)),
    (tensorInsert i).coeFn_compLpL (p := 2) (μ := solid) (solidHarmonicLp j),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid (solidHarmonic j)] with n hP hI hS
  rw [hP,show (tensorInsertLp i (solidHarmonicLp j)) n =
    tensorInsert i ((ContinuousMap.toLp 2 solid ℝ (solidHarmonic j)) n) from hI,hS]
  rfl

/-- The parity basis obligation is exactly the inclusion of the projected
Cartesian scalar harmonics in the closed span of the two tensor parities. -/
theorem focusingTensorModeLp_dense_iff_coordinates (H : Harmonics) :
    (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure = ⊤ ↔
      ∀ (i : Axis × Axis) (j : SolidHarmonicIndex), focusingProjectedScalarCoordinate i j ∈
        (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure := by
  let C := (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure
  let P := focusingTensorProjectLp.codRestrict focusingTensorSubspace focusingTensorProjectLp_mem
  change C = ⊤ ↔ _
  constructor
  · intro h i j
    change focusingProjectedScalarCoordinate i j ∈ C
    rw [h]
    exact Submodule.mem_top
  · intro h
    refine top_unique fun z _ => ?_
    have hz : P z.val = z := Subtype.ext (focusingTensorProjectLp_fix z.property)
    rw [← hz]
    have hsum := congrArg P (tensorLp_sum_coordinates z.val)
    rw [map_sum] at hsum
    rw [← hsum]
    refine Submodule.sum_mem C fun i _ => ?_
    exact solidHarmonicLp_mem_of_modes C (Submodule.isClosed_topologicalClosure _)
      (P.comp (tensorInsertLp i)) (h i) _

end QG.Scalar.Laboratory
