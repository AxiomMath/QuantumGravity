import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingEquivariance
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.DefectCopies
import QG.Canonical.BlackHoles.EmissionCovariance

/-! The actual completed defect columns define the old-to-late blocks
and the old image of the occupied factor. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH ContinuousLinearMap MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedBlocks

open MovingPhysicalLevels (Heads HeadVacancyOrthogonal)
open private hasSum_projections from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections
open private range_projection_eq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {lower : ℕ → ℝ} (E : ℕ → QG.Scalar.Microscopic.DefectData x.H) {Q : ℕ → Op x.H}
  (hQ : ∀ j, (E j).source = Q j)

/-- The actual final projection of the completed old column at each dyad. -/
def oldProjector (j : ℕ) : Op x.H := (E j).second * (E j).second.adjoint

private theorem range_fixed {U : Op x.H} (hU : IsIdempotentElem U) (v : U.range) :
    U v.val = v.val := by
  obtain ⟨y, hy⟩ := v.property
  rw [← hy]
  exact DFunLike.congr_fun hU y

include hQ in
private theorem second_after_source (j : ℕ) (v : x.H.E) :
    (E j).second (Q j v) = (E j).second v := by
  rw [← hQ j]
  exact DFunLike.congr_fun (E j).second_supported v

include hQ in
private theorem adjoint_after_second (j : ℕ) (v : x.H.E) :
    (E j).second.adjoint ((E j).second v) = Q j v :=
  (DFunLike.congr_fun (E j).second_initial v).trans (DFunLike.congr_fun (hQ j) v)

include hQ in
private theorem source_after_adjoint (j : ℕ) (v : x.H.E) :
    Q j ((E j).second.adjoint v) = (E j).second.adjoint v := by
  have h := congrArg star (E j).second_supported
  rw [star_mul, (E j).sourceProjection.isSelfAdjoint.star_eq, hQ j, star_eq_adjoint] at h
  exact DFunLike.congr_fun h v

include hQ in
private theorem second_mem (j : ℕ) (v : x.H.E) :
    (E j).second v ∈ (oldProjector E j).range :=
  ⟨(E j).second v, by
    change (E j).second ((E j).second.adjoint ((E j).second v)) = (E j).second v
    rw [adjoint_after_second E hQ, second_after_source E hQ]⟩

/-- On the actual old and late ranges the transfer is the second column's
adjoint, with the second column as its inverse. -/
def block (j : ℕ) : (oldProjector E j).range ≃ₗᵢ[ℂ] (Q j).range where
  toFun u := ⟨(E j).second.adjoint u.val,
    ⟨(E j).second.adjoint u.val, source_after_adjoint E hQ j u.val⟩⟩
  invFun v := ⟨(E j).second v.val, second_mem E hQ j v.val⟩
  map_add' u v := Subtype.ext ((E j).second.adjoint.map_add u.val v.val)
  map_smul' a v := Subtype.ext ((E j).second.adjoint.map_smul a v.val)
  left_inv u := Subtype.ext (range_fixed (E j).second_rangeProjection.isIdempotentElem u)
  right_inv v := Subtype.ext (by
    change (E j).second.adjoint ((E j).second v.val) = v.val
    rw [adjoint_after_second E hQ]
    apply range_fixed _ v
    rw [← hQ j]
    exact (E j).sourceProjection.isIdempotentElem)
  norm_map' u := by
    change ‖(E j).second.adjoint u.val‖ = ‖u.val‖
    calc
      _ = ‖(E j).second ((E j).second.adjoint u.val)‖ := by
        rw [(E j).second_norm, hQ j, source_after_adjoint E hQ]
      _ = ‖u.val‖ := congrArg norm
        (range_fixed (E j).second_rangeProjection.isIdempotentElem u)

theorem block_apply (j : ℕ) (v : (oldProjector E j).range) :
    (block E hQ j v).val = (E j).second.adjoint v.val := rfl

theorem block_symm_apply (j : ℕ) (v : (Q j).range) :
    ((block E hQ j).symm v).val = (E j).second v.val := rfl

/-- The orthogonal projection onto the closed sum of the actual old ranges. -/
def image : Op x.H :=
  (⨆ j, (oldProjector E j).range).topologicalClosure.starProjection

theorem image_range :
    (image E).range = (⨆ j, (oldProjector E j).range).topologicalClosure :=
  Submodule.range_starProjection _

private theorem image_project : IsStarProjection (image E) :=
  ⟨Submodule.isIdempotentElem_starProjection _, isSelfAdjoint_starProjection _⟩

private theorem image_sum (H : Heads x (oldProjector E)) (v : x.H.E) :
    HasSum (fun j => oldProjector E j v) (image E v) := by
  let P := oldProjector E
  let S (j : ℕ) := (P j).range
  let (j : ℕ) : CompleteSpace (S j) :=
    (show IsIdempotentElem (P j) from (H.project j).2).isClosed_range.completeSpace_coe
  have hS : Pairwise (fun i j => S i ⟂ S j) := by
    intro i j hij
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change ⟪P i a, P j b⟫_ℂ = 0
    rw [← (P i).adjoint_inner_right, show (P i).adjoint = P i from (H.project i).1.star_eq]
    change ⟪a, (P i * P j) b⟫_ℂ = 0
    rw [H.apart hij, zero_apply, inner_zero_right]
  have hproj (j : ℕ) : (S j).starProjection = P j := by
    apply range_projection_eq
      ⟨Submodule.isIdempotentElem_starProjection _, isSelfAdjoint_starProjection _⟩
      ⟨(H.project j).2, (H.project j).1⟩
    change ((S j).starProjection.range : Set x.H.E) = (S j : Set x.H.E)
    rw [Submodule.range_starProjection]
  exact (hasSum_projections S hS v).congr_fun (fun j => DFunLike.congr_fun (hproj j).symm v)

/-- Install exactly the actual old and late head families before
selecting the occupied factor in the final physical map. -/
def data (H : Heads x (oldProjector E)) (K : Heads x Q)
    (oldApart : HeadVacancyOrthogonal p .old lower (oldProjector E))
    (lateApart : HeadVacancyOrthogonal p .late lower Q) :
    MovingPhysicalInstallation.Data p (oldProjector E) Q lower where
  oldHeads := H
  lateHeads := K
  oldApart := oldApart
  lateApart := lateApart
  block := block E hQ
  image := image E
  imageProject := image_project E
  imageSum := image_sum E H

variable (H : Heads x (oldProjector E)) (K : Heads x Q)
  (oldApart : HeadVacancyOrthogonal p .old lower (oldProjector E))
  (lateApart : HeadVacancyOrthogonal p .late lower Q)

private theorem intertwines_of_second {T : x.H.E → x.H.E}
    (invariant : ∀ j, MapsTo T ((Q j).range : Set x.H.E) (Q j).range)
    (action : ∀ j v, (E j).second (T v) = T ((E j).second v)) :
    MovingEquivariance.PhysicalIntertwining (data E hQ H K oldApart lateApart) T := by
  intro j u v hv
  let L := block E hQ j
  let z : (Q j).range := ⟨T (L u).val, invariant j (L u).property⟩
  have hz : L.symm z = v := by
    apply Subtype.ext
    change (E j).second (T (L u).val) = v.val
    rw [action]
    have h := congrArg Subtype.val (L.symm_apply_apply u)
    change (E j).second (L u).val = u.val at h
    rw [h, hv]
  change (L v).val = z.val
  rw [← hz, L.apply_symm_apply]

/-- Covariance of the second column implies covariance of every physical
block transfer. This passes through the inverse action on the late range. -/
theorem blockActions (h : ∀ j, QG.Canonical.EmissionCovariance.Data (x := x) (E j).second) :
    MovingEquivariance.BlockActions (data E hQ H K oldApart lateApart) where
  momentum U hU := by
    apply intertwines_of_second E hQ H K oldApart lateApart
    · intro j
      let V := (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U
      have hV : MeasurableSet V := ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hU
      rw [← BindingFirstCopies.momentum_cut_eq x U]
      exact K.momentum j V hV
    · intro j v
      exact DFunLike.congr_fun ((h j).momentum U hU).eq v
  sign := intertwines_of_second E hQ H K oldApart lateApart K.sign (fun j => (h j).scalar)
  mate := intertwines_of_second E hQ H K oldApart lateApart K.mate (fun j => (h j).mate)
  rotation A hA :=
    intertwines_of_second E hQ H K oldApart lateApart (fun j => K.rotation j A hA)
      (fun j => (h j).rotation A hA)

/-- The inverse of the completed ambient occupied map is the actual
second column on every input to the full late projector. -/
theorem unitary_symm_apply (j : ℕ) (v : x.H.E) :
    (MovingCompletion.unitary (data E hQ H K oldApart lateApart).completion).symm (Q j v) =
      (E j).second v := by
  let D := data E hQ H K oldApart lateApart
  let w : (Q j).range := ⟨Q j v, ⟨v, rfl⟩⟩
  let u := (D.block j).symm w
  have hh := MovingEquivariance.unitary_apply_block D j u
  rw [show D.block j u = w from (D.block j).apply_symm_apply w] at hh
  have he := (MovingCompletion.unitary D.completion).symm_apply_eq.mpr hh.symm
  exact he.trans (second_after_source E hQ j v)

end QG.Scalar.Binding.OccupiedBlocks
