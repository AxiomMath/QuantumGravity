import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreActions
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Orthogonal completion of the measured released positive isometry. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open PhysicalClockMateCuts (Coefficients)
open private packedPositiveMask from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreActions

section OrthogonalSum

variable {Z E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (T : Submodule ℂ E) (e : Z →ₗᵢ[ℂ] E) (he : e.toLinearMap.range ≤ T)

private abbrev RelativeReserve := T ⊓ e.toLinearMap.rangeᗮ

private def sumInto : WithLp 2 (Z × RelativeReserve T e) →ₗᵢ[ℂ] T where
  toFun p := ⟨e p.fst + p.snd.val, T.add_mem (he ⟨p.fst,rfl⟩) p.snd.property.1⟩
  map_add' p q := Subtype.ext (by
    change e (p.fst + q.fst) + (p.snd.val + q.snd.val) =
      (e p.fst + p.snd.val) + (e q.fst + q.snd.val)
    rw [map_add, add_add_add_comm])
  map_smul' k p := Subtype.ext (by
    change e (k • p.fst) + k • p.snd.val = k • (e p.fst + p.snd.val)
    rw [map_smul, smul_add])
  norm_map' p := by
    have ho : ⟪e p.fst, p.snd.val⟫_ℂ = 0 :=
      (e.toLinearMap.range.mem_orthogonal _).mp p.snd.property.2 _ ⟨p.fst,rfl⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖e p.fst + p.snd.val‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖e p.fst + p.snd.val‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd.val‖ ^ 2
    simpa only [pow_two, e.norm_map] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho

private theorem sumInto_surjective : Function.Surjective (sumInto T e he) := by
  let M := e.toLinearMap.range
  let _ : CompleteSpace M := (e.isometry.isUniformInducing.isComplete_range).completeSpace_coe
  intro z
  let p := M.orthogonalProjectionOnto z.val
  let r : RelativeReserve T e :=
    ⟨z.val - p.val, T.sub_mem z.property (he p.property), M.sub_starProjection_mem_orthogonal _⟩
  obtain ⟨v,hv⟩ := p.property
  refine ⟨WithLp.toLp 2 (v,r), Subtype.ext ?_⟩
  change e v + (z.val - p.val) = z.val
  rw [show e v = p.val from hv]
  abel

private def positiveSum : WithLp 2 (Z × RelativeReserve T e) ≃ₗᵢ[ℂ] T :=
  LinearIsometryEquiv.ofSurjective (sumInto T e he) (sumInto_surjective T e he)

private theorem positiveSum_apply (u : Z) (v : RelativeReserve T e) :
    (positiveSum T e he (WithLp.toLp 2 (u,v))).val = e u + v.val := rfl

end OrthogonalSum

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

theorem mem_packedPositive (b : Coefficients B j) :
    b ∈ PackedPositive B j ↔ packedPositiveMask B j b = b := by
  change (1 - packedPositiveMask B j) b = 0 ↔ _
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

theorem mem_physicalPositive (v : x.H.E) :
    v ∈ PhysicalPositive B j ↔ signedLateProjection B true j v = v := by
  change (1 - signedLateProjection B true j) v = 0 ↔ _
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

private theorem lateRange_closed : IsClosed ((LateRange a hj) : Set (Native a j)) := by
  let R := lateRead a hj
  have he : LateRange a hj = (1 - (R.comp R.adjoint)).ker := by
    ext g
    constructor
    · intro hg
      change (1 - R.comp R.adjoint) g = 0
      rw [sub_apply, comp_apply, one_apply_eq_self, sub_eq_zero]
      exact (lateRead_adjoint_on_range (⟨g,hg⟩ : LateRange a hj)).symm
    · intro hg
      change (1 - R.comp R.adjoint) g = 0 at hg
      rw [sub_apply, comp_apply, one_apply_eq_self, sub_eq_zero] at hg
      exact ⟨R.adjoint g,hg.symm⟩
  rw [he]
  exact (1 - R.comp R.adjoint).isClosed_ker

private theorem physical_le :
    (nativePhysicalEmbedding (a := a) (hj := hj)).toLinearMap.range ≤ PhysicalPositive B j := by
  rintro _ ⟨g,rfl⟩
  exact (mem_physicalPositive _).mpr (physicalReleased_positive g)

variable [SFinite (a.released.placement (r j)).labelMeasure]

private theorem packed_le (code : NativeCode a j) (hKeys : NativeKeySupport a hj) :
    (measuredEmbedding code hKeys).toLinearMap.range ≤ PackedPositive B j := by
  rintro _ ⟨g,rfl⟩
  exact (mem_packedPositive _).mpr (packedCoefficients_positive code g)

variable (code : NativeCode a j) (hKeys : NativeKeySupport a hj)
  (U : PositiveReserveFill code hKeys)

/-- The canonical identification of the measured released range and its
physical positive reserve extends to a unitary of the full positive halves. -/
def positiveExtension : PackedPositive B j ≃ₗᵢ[ℂ] PhysicalPositive B j := by
  let _ : CompleteSpace (LateRange a hj) := lateRange_closed.completeSpace_coe
  exact ((positiveSum _ _ (packed_le code hKeys)).symm.trans
    ((LinearIsometryEquiv.refl ℂ (LateRange a hj)).withLpProdCongr 2 U)).trans
    (positiveSum _ _ physical_le)

/-- Insert the released coefficient into the true positive carrier. -/
def packedReleased (g : LateRange a hj) : PackedPositive B j :=
  ⟨measuredEmbedding code hKeys g, packed_le code hKeys ⟨g,rfl⟩⟩

/-- Insert the released physical field into the true positive carrier. -/
def physicalReleasedPositive (g : LateRange a hj) : PhysicalPositive B j :=
  ⟨physicalReleased g, (mem_physicalPositive _).mpr (physicalReleased_positive g)⟩

theorem positiveExtension_sum (g : LateRange a hj) (r : packedPositiveReserve code hKeys) :
    positiveExtension code hKeys U (packedReleased code hKeys g + ⟨r.val,r.property.1⟩) =
      physicalReleasedPositive g + ⟨(U r).val,(U r).property.1⟩ := by
  let _ : CompleteSpace (LateRange a hj) := lateRange_closed.completeSpace_coe
  have h : packedReleased code hKeys g + ⟨r.val,r.property.1⟩ =
      positiveSum _ _ (packed_le code hKeys) (WithLp.toLp 2 (g,r)) := by
    apply Subtype.ext
    exact (positiveSum_apply _ _ _ g r).symm
  rw [h]
  change positiveSum _ _ physical_le
    (((LinearIsometryEquiv.refl ℂ (LateRange a hj)).withLpProdCongr 2 U)
      ((positiveSum _ _ (packed_le code hKeys)).symm
        (positiveSum _ _ (packed_le code hKeys) (WithLp.toLp 2 (g,r))))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply Subtype.ext
  exact positiveSum_apply _ _ _ g (U r)

theorem positiveExtension_released (g : LateRange a hj) :
    positiveExtension code hKeys U (packedReleased code hKeys g) = physicalReleasedPositive g := by
  have h₁ : (⟨(0 : packedPositiveReserve code hKeys).val, (0 : packedPositiveReserve code hKeys).property.1⟩ :
      PackedPositive B j) = 0 := rfl
  have h₂ : (⟨(U 0).val, (U 0).property.1⟩ : PhysicalPositive B j) = 0 := by
    apply Subtype.ext
    rw [map_zero]
    rfl
  simpa only [h₁,h₂,add_zero] using positiveExtension_sum code hKeys U g 0

theorem positiveExtension_reserve (r : packedPositiveReserve code hKeys) :
    positiveExtension code hKeys U ⟨r.val,r.property.1⟩ = ⟨(U r).val,(U r).property.1⟩ := by
  simpa [packedReleased, physicalReleasedPositive, physicalReleased] using
    positiveExtension_sum code hKeys U 0 r

theorem positiveExtension_symm_released (g : LateRange a hj) :
    (positiveExtension code hKeys U).symm (physicalReleasedPositive g) = packedReleased code hKeys g := by
  rw [← positiveExtension_released code hKeys U, LinearIsometryEquiv.symm_apply_apply]

theorem positiveExtension_symm_reserve (r : physicalPositiveReserve a hj) :
    (positiveExtension code hKeys U).symm ⟨r.val,r.property.1⟩ =
      ⟨(U.symm r).val,(U.symm r).property.1⟩ := by
  apply (positiveExtension code hKeys U).injective
  rw [LinearIsometryEquiv.apply_symm_apply, positiveExtension_reserve]
  apply Subtype.ext
  change r.val = (U (U.symm r)).val
  exact congrArg (fun z : physicalPositiveReserve a hj => z.val) (U.apply_symm_apply r).symm

/-- Every actual positive packed vector splits into a native released vector
and an orthogonal reserve coefficient. -/
theorem packedPositive_split (b : PackedPositive B j) :
    ∃ g : LateRange a hj, ∃ r : packedPositiveReserve code hKeys,
      b = packedReleased code hKeys g + ⟨r.val,r.property.1⟩ := by
  let _ : CompleteSpace (LateRange a hj) := lateRange_closed.completeSpace_coe
  obtain ⟨v,hv⟩ := (positiveSum _ _ (packed_le code hKeys)).surjective b
  refine ⟨v.fst,v.snd,Subtype.ext ?_⟩
  exact (congrArg Subtype.val hv).symm

/-- Agreement of two additive actions on the released image and reserve
propagates through the unitary on the whole positive half. -/
theorem positiveExtension_intertwines
    (A : PackedPositive B j →+ PackedPositive B j)
    (D : PhysicalPositive B j →+ PhysicalPositive B j)
    (hReleased : ∀ g, positiveExtension code hKeys U (A (packedReleased code hKeys g)) =
      D (physicalReleasedPositive g))
    (hReserve : ∀ r : packedPositiveReserve code hKeys,
      positiveExtension code hKeys U (A ⟨r.val,r.property.1⟩) = D ⟨(U r).val,(U r).property.1⟩)
    (b : PackedPositive B j) :
    positiveExtension code hKeys U (A b) = D (positiveExtension code hKeys U b) := by
  obtain ⟨g,r,rfl⟩ := packedPositive_split code hKeys b
  rw [map_add, map_add, positiveExtension_sum, map_add, hReleased, hReserve]

end QG.Scalar.Microscopic.ReleasedClockResolution
