import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockRotation

/-! Orthogonal sum of the two-copy clock rotations over every late block.
The unused ambient complement carries the identity. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace Classical

namespace QG.Scalar.Microscopic

variable {H : Hilbert}

namespace ClockRotationData

variable (D : ClockRotationData H)

theorem active_columns (v w : H.E) :
    D.activeProjection (D.source v + D.image w) = D.source v + D.image w := by
  obtain ⟨hq, hi⟩ := D.coordinates v w
  change D.source (D.source v + D.image w) + D.image (D.image.adjoint (D.source v + D.image w)) = _
  rw [hq, hi]
  exact congrArg (D.source v + ·) (DFunLike.congr_fun D.image_supported w)

theorem active_operator (v w : H.E) :
    D.activeProjection (D.operator (D.source v + D.image w)) =
      D.operator (D.source v + D.image w) := by
  let a := D.cosine v - D.sine w
  let b := D.sine v + D.cosine w
  have ha : D.source a = a := by
    rw [map_sub, show D.source (D.cosine v) = D.cosine v from DFunLike.congr_fun D.source_cosine v,
      show D.source (D.sine w) = D.sine w from DFunLike.congr_fun D.source_sine w]
  rw [D.operator_columns]
  change D.activeProjection (a + D.image b) = a + D.image b
  simpa only [ha] using D.active_columns a b

theorem active_zero_iff (v : H.E) :
    D.activeProjection v = 0 ↔ D.source v = 0 ∧ D.image.adjoint v = 0 := by
  constructor
  · intro hv
    obtain ⟨hq, hi⟩ := D.coordinates v (D.image.adjoint v)
    change D.source v + D.image (D.image.adjoint v) = 0 at hv
    rw [hv, map_zero, eq_comm] at hq hi
    have hI : D.source (D.image.adjoint v) = D.image.adjoint v := by
      have he : D.source * D.image.adjoint = D.image.adjoint := by
        change D.source * star D.image = star D.image
        simpa only [star_mul, D.sourceProjection.isSelfAdjoint.star_eq] using
          congrArg star D.image_supported
      exact DFunLike.congr_fun he v
    exact ⟨hq, hI ▸ hi⟩
  · rintro ⟨hq, hi⟩
    change D.source v + D.image (D.image.adjoint v) = 0
    rw [hq, hi, map_zero, add_zero]

private theorem preserves_range (v : H.E) (hv : v ∈ D.activeProjection.range) :
    D.unitary v ∈ D.activeProjection.range := by
  obtain ⟨u, rfl⟩ := hv
  exact ⟨D.unitary (D.activeProjection u), D.active_operator u (D.image.adjoint u)⟩

private theorem inverse_preserves_range (v : H.E) (hv : v ∈ D.activeProjection.range) :
    D.unitary.symm v ∈ D.activeProjection.range := by
  obtain ⟨u, rfl⟩ := hv
  rw [D.unitary_symm_apply]
  exact ⟨D.reverse.operator (D.activeProjection u), D.reverse.active_operator u (D.image.adjoint u)⟩

/-- Restriction to the range of the projection of the two columns. -/
def onRange : D.activeProjection.range ≃ₗᵢ[ℂ] D.activeProjection.range where
  toFun v := ⟨D.unitary (v : H.E), D.preserves_range _ v.property⟩
  invFun v := ⟨D.unitary.symm (v : H.E), D.inverse_preserves_range _ v.property⟩
  left_inv v := Subtype.ext (D.unitary.symm_apply_apply v)
  right_inv v := Subtype.ext (D.unitary.apply_symm_apply v)
  map_add' v w := Subtype.ext (map_add D.unitary (v : H.E) (w : H.E))
  map_smul' a v := Subtype.ext (map_smul D.unitary a (v : H.E))
  norm_map' v := D.unitary.norm_map v

/-- For the physical order (Y_e^* X_b^* R X_b), the clock and
completed emission columns have the required signs. -/
theorem relative_columns (X Y : Unitary H H) (second : Op H)
    (hImage : ∀ w, D.image w = X (Y (second w)))
    (hOriginal : ∀ v, Y (X.symm (D.source v)) = X.symm (D.source v)) (v w : H.E) :
    Y.symm (X.symm (D.unitary (D.source v + D.image w))) =
      X.symm (D.cosine v - D.sine w) + second (D.sine v + D.cosine w) ∧
    Y.symm (X.symm (D.unitary.symm (D.source v + D.image w))) =
      X.symm (D.cosine v + D.sine w) + second (-D.sine v + D.cosine w) := by
  have hc (u : H.E) : D.source (D.cosine u) = D.cosine u :=
    DFunLike.congr_fun D.source_cosine u
  have hs (u : H.E) : D.source (D.sine u) = D.sine u :=
    DFunLike.congr_fun D.source_sine u
  have hkeep (z : H.E) (hz : D.source z = z) : Y.symm (X.symm z) = X.symm z := by
    apply Y.injective
    rw [Y.apply_symm_apply, ← hz, hOriginal]
  have hplace (z : H.E) : Y.symm (X.symm (D.image z)) = second z := by
    rw [hImage, X.symm_apply_apply, Y.symm_apply_apply]
  constructor
  · rw [D.unitary_apply, D.operator_columns, map_add, map_add, hplace, hkeep]
    rw [map_sub, hc, hs]
  · rw [D.unitary_symm_apply, D.reverse_columns, map_add, map_add, hplace, hkeep]
    rw [map_add, hc, hs]

end ClockRotationData

/-- The full two-column projections are mutually orthogonal over all labels
and both chart sides. -/
structure ClockBlocks (H : Hilbert) (ι : Type) where
  block : ι → ClockRotationData H
  apart : Pairwise (fun i j => (block i).activeProjection * (block j).activeProjection = 0)

namespace ClockBlocks

variable {ι : Type} (A : ClockBlocks H ι)

private def range (i : ι) : Submodule ℂ H.E := (A.block i).activeProjection.range

private def total : Submodule ℂ H.E := (⨆ i, A.range i).topologicalClosure

private theorem range_le_total (i : ι) : A.range i ≤ A.total :=
  (le_iSup A.range i).trans (Submodule.le_topologicalClosure _)

private instance total_complete : CompleteSpace A.total :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem range_closed (i : ι) : IsClosed (A.range i : Set H.E) := by
  convert isClosed_eq (A.block i).activeProjection.continuous continuous_id using 1
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact DFunLike.congr_fun (A.block i).activeProjection_project.isIdempotentElem w
  · intro hv
    exact ⟨v, hv⟩

private instance range_complete (i : ι) : CompleteSpace (A.range i) :=
  (A.range_closed i).completeSpace_coe

private theorem projection_eq (i : ι) :
    (A.block i).activeProjection = (A.range i).starProjection := by
  exact (isStarProjection_iff_eq_starProjection_range.mp (A.block i).activeProjection_project).2

private theorem mem_complement (v : H.E) : v ∈ A.totalᗮ ↔
    ∀ i, (A.block i).activeProjection v = 0 := by
  rw [total, Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  simp only [A.projection_eq, Submodule.starProjection_apply_eq_zero_iff]

private theorem ranges_orthogonal {i j : ι} (h : i ≠ j) : A.range i ⟂ A.range j := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  change ⟪(A.block i).activeProjection v, (A.block j).activeProjection w⟫_ℂ = 0
  rw [← (A.block i).activeProjection.adjoint_inner_right,
    (A.block i).activeProjection_project.isSelfAdjoint.adjoint_eq]
  change ⟪v, ((A.block i).activeProjection * (A.block j).activeProjection) w⟫_ℂ = 0
  rw [A.apart h, zero_apply, inner_zero_right]

private def component : Option ι → Submodule ℂ H.E
  | none => A.totalᗮ
  | some i => A.range i

private instance component_complete (i : Option ι) : CompleteSpace (A.component i) := by
  cases i with
  | none => exact (Submodule.isClosed_orthogonal _).completeSpace_coe
  | some i => exact (A.range_closed i).completeSpace_coe

private theorem component_orthogonal {i j : Option ι} (h : i ≠ j) :
    A.component i ⟂ A.component j := by
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some j =>
      apply Submodule.isOrtho_comm.mp
      exact Submodule.isOrtho_iff_le.mpr
        ((A.range_le_total j).trans (Submodule.le_orthogonal_orthogonal _))
  | some i =>
    cases j with
    | none =>
      apply Submodule.isOrtho_iff_le.mpr
      exact (A.range_le_total i).trans (Submodule.le_orthogonal_orthogonal _)
    | some j => exact A.ranges_orthogonal (fun he => h (congrArg some he))

private abbrev inclusion (i : Option ι) : A.component i →ₗᵢ[ℂ] H.E :=
  (A.component i).subtypeₗᵢ

private theorem total_covered : ⊤ ≤ (⨆ i, A.component i).topologicalClosure := by
  rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := A.total)]
  apply sup_le
  · apply Submodule.topologicalClosure_mono
    apply iSup_le
    intro i
    exact le_iSup A.component (some i)
  · exact (le_iSup A.component none).trans (Submodule.le_topologicalClosure _)

private theorem input : IsHilbertSum ℂ (fun i => A.component i) A.inclusion :=
  IsHilbertSum.mkInternal (𝕜 := ℂ) A.component
    (OrthogonalFamily.of_pairwise fun _ _ => A.component_orthogonal) A.total_covered

private def transition (i : Option ι) : A.component i ≃ₗᵢ[ℂ] A.component i :=
  match i with
  | none => LinearIsometryEquiv.refl ℂ _
  | some i => (A.block i).onRange

private def outputInclusion (i : Option ι) : A.component i →ₗᵢ[ℂ] H.E :=
  (A.inclusion i).comp (A.transition i).toLinearIsometry

private theorem output_orthogonal :
    OrthogonalFamily ℂ (fun i => A.component i) A.outputInclusion := by
  intro i j hij v w
  exact Submodule.isOrtho_iff_inner_eq.mp (A.component_orthogonal hij)
    (A.transition i v : H.E) (A.transition i v).property
    (A.transition j w : H.E) (A.transition j w).property

private theorem output_range (i : Option ι) :
    (A.outputInclusion i).toLinearMap.range = A.component i := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact (A.transition i w).property
  · intro hv
    refine ⟨(A.transition i).symm ⟨v, hv⟩, ?_⟩
    exact congrArg Subtype.val ((A.transition i).apply_symm_apply ⟨v, hv⟩)

private theorem output : IsHilbertSum ℂ (fun i => A.component i) A.outputInclusion :=
  IsHilbertSum.mk A.output_orthogonal (by simpa only [A.output_range] using A.total_covered)

/-- One unitary on the entire ambient Hilbert space, including both
infinite collections of clock signs and the perpendicular complement. -/
def unitary : Unitary H H :=
  A.input.linearIsometryEquiv.trans A.output.linearIsometryEquiv.symm

private theorem unitary_on (i : Option ι) (v : A.component i) :
    A.unitary (v : H.E) = (A.transition i v : H.E) := by
  change A.output.linearIsometryEquiv.symm (A.input.linearIsometryEquiv (A.inclusion i v)) = _
  rw [← A.input.linearIsometryEquiv_symm_apply_single v, LinearIsometryEquiv.apply_symm_apply,
    A.output.linearIsometryEquiv_symm_apply_single]
  rfl

theorem unitary_block (i : ι) {v : H.E} (hv : v ∈ A.range i) :
    A.unitary v = (A.block i).unitary v :=
  A.unitary_on (some i) ⟨v, hv⟩

theorem unitary_columns (i : ι) (v w : H.E) :
    A.unitary ((A.block i).source v + (A.block i).image w) =
      (A.block i).cosine v - (A.block i).sine w +
        (A.block i).image ((A.block i).sine v + (A.block i).cosine w) := by
  let z := (A.block i).source v + (A.block i).image w
  rw [show A.unitary z = (A.block i).unitary z from
    A.unitary_block i ⟨z, (A.block i).active_columns v w⟩,
    (A.block i).unitary_apply, (A.block i).operator_columns]

theorem unitary_rest (v : H.E)
    (h : ∀ i, (A.block i).source v = 0 ∧ (A.block i).image.adjoint v = 0) :
    A.unitary v = v :=
  A.unitary_on none ⟨v, (A.mem_complement v).mpr fun i => ((A.block i).active_zero_iff v).mpr (h i)⟩

theorem inverse_block (i : ι) {v : H.E} (hv : v ∈ A.range i) :
    A.unitary.symm v = (A.block i).unitary.symm v := by
  exact (A.unitary.symm_apply_eq.mpr
    ((A.unitary_block i ((A.block i).inverse_preserves_range v hv)).trans
      ((A.block i).unitary.apply_symm_apply v)).symm)

theorem inverse_columns (i : ι) (v w : H.E) :
    A.unitary.symm ((A.block i).source v + (A.block i).image w) =
      (A.block i).cosine v + (A.block i).sine w +
        (A.block i).image (-(A.block i).sine v + (A.block i).cosine w) := by
  let z := (A.block i).source v + (A.block i).image w
  rw [show A.unitary.symm z = (A.block i).unitary.symm z from
    A.inverse_block i ⟨z, (A.block i).active_columns v w⟩,
    (A.block i).unitary_symm_apply, (A.block i).reverse_columns]

theorem inverse_rest (v : H.E)
    (h : ∀ i, (A.block i).source v = 0 ∧ (A.block i).image.adjoint v = 0) :
    A.unitary.symm v = v :=
  A.unitary.symm_apply_eq.mpr (A.unitary_rest v h).symm

private def coordinates (v : H.E) : lp (fun i => A.component i) 2 :=
  A.input.linearIsometryEquiv v

private theorem sourceSum (v : H.E) :
    HasSum (fun i => (A.coordinates v i : H.E)) v := by
  have hs := A.input.hasSum_linearIsometryEquiv_symm (A.coordinates v)
  change HasSum (fun i => (A.coordinates v i : H.E))
    (A.input.linearIsometryEquiv.symm (A.input.linearIsometryEquiv v)) at hs
  rwa [LinearIsometryEquiv.symm_apply_apply] at hs

private theorem coordinate_eq (v : H.E) (i : ι) :
    (A.coordinates v (some i) : H.E) = (A.block i).activeProjection v := by
  rw [A.projection_eq]
  apply HasSum.unique _ ((A.sourceSum v).mapL (A.range i).starProjection)
  have he : (A.range i).starProjection (A.coordinates v (some i) : H.E) =
      (A.coordinates v (some i) : H.E) :=
    Submodule.starProjection_eq_self_iff.mpr (A.coordinates v (some i)).property
  rw [← he]
  apply hasSum_single (some i)
  intro j hj
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (Submodule.isOrtho_iff_le.mp (A.component_orthogonal hj) (A.coordinates v j).property)

/-- Strong localization of any operator fixing the common complement. -/
theorem correctionSum (U : Unitary H H)
    (hU : ∀ v, (∀ i, (A.block i).activeProjection v = 0) → U v = v) (v : H.E) :
    HasSum (fun i => (unitaryOp U - 1) ((A.block i).activeProjection v)) (U v - v) := by
  let R := unitaryOp U - 1
  have hs := (A.sourceSum v).mapL R
  have hs' := (Option.some_injective _).hasSum_iff
    (f := fun i => R (A.coordinates v i : H.E)) (a := R v)
  have hn : ∀ i ∉ Set.range (some : ι → Option ι), R (A.coordinates v i : H.E) = 0 := by
    rintro (none | i) hi
    · let z := (A.coordinates v none : H.E)
      have hz : z ∈ A.totalᗮ := (A.coordinates v none).property
      change U z - z = 0
      rw [hU z ((A.mem_complement z).mp hz), sub_self]
    · exact (hi ⟨i, rfl⟩).elim
  exact ((hs' hn).mpr hs).congr_fun fun i => congrArg R (A.coordinate_eq v i).symm

/-- Symmetries on the full orthogonal sum follow from their intertwinings
on each spectral block and on the common complement. -/
theorem intertwines (T : H.E →+ H.E) (hT : Continuous T)
    (hQ : ∀ i v, (A.block i).activeProjection (T v) = T ((A.block i).activeProjection v))
    (hLocal : ∀ i v, (A.block i).unitary (T v) = T ((A.block i).unitary v))
    (v : H.E) :
    A.unitary (T v) = T (A.unitary v) ∧ A.unitary.symm (T v) = T (A.unitary.symm v) := by
  have fwd (w : H.E) : A.unitary (T w) = T (A.unitary w) := by
    have hp' (i : Option ι) :
        A.unitary (T (A.coordinates w i : H.E)) = T (A.unitary (A.coordinates w i : H.E)) := by
      cases i with
      | none =>
        let z := (A.coordinates w none : H.E)
        have hz := (A.mem_complement z).mp (A.coordinates w none).property
        have hTz (i : ι) : (A.block i).activeProjection (T z) = 0 := by rw [hQ, hz, map_zero]
        change A.unitary (T z) = T (A.unitary z)
        rw [A.unitary_rest _ (fun i => ((A.block i).active_zero_iff _).mp (hTz i)),
          A.unitary_rest _ (fun i => ((A.block i).active_zero_iff _).mp (hz i))]
      | some i =>
        let z := (A.coordinates w (some i) : H.E)
        have hz : z ∈ A.range i := (A.coordinates w (some i)).property
        have hi : (A.block i).activeProjection z = z := by
          rcases hz with ⟨u, hu⟩
          rw [← hu]
          exact DFunLike.congr_fun (A.block i).activeProjection_project.isIdempotentElem u
        have hTz : T z ∈ A.range i := ⟨T z, by
          change (A.block i).activeProjection (T z) = T z
          rw [hQ, hi]⟩
        change A.unitary (T z) = T (A.unitary z)
        rw [A.unitary_block i hTz, A.unitary_block i hz, hLocal]
    have hs := A.sourceSum w
    exact ((hs.map T hT).mapL (unitaryOp A.unitary)).unique
      (((hs.mapL (unitaryOp A.unitary)).map T hT).congr_fun fun i => hp' i)
  refine ⟨fwd v, A.unitary.injective ?_⟩
  rw [A.unitary.apply_symm_apply, fwd, A.unitary.apply_symm_apply]

end ClockBlocks

end QG.Scalar.Microscopic
