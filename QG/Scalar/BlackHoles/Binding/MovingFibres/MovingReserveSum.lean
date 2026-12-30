import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections

/-! Projection onto the orthogonal sum of actual moving cell embeddings. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped InnerProductSpace

namespace QG.Scalar.Binding.MovingReserveSum

open private hasSum_projections from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections

variable {H : Hilbert} {ι : Type} {E : ι → Hilbert} (J : ∀ a, Iso (E a) H)

private def space (a : ι) : Submodule ℂ H.E := (J a).toContinuousLinearMap.range

private instance space_complete (a : ι) : CompleteSpace (space J a) :=
  (((J a).isometry.isClosedEmbedding.isClosed_range : IsClosed (space J a : Set H.E))).completeSpace_coe

private theorem projector_starProjection (a : ι) :
    projector (J a) = (space J a).starProjection := by
  let A := (J a).toContinuousLinearMap
  apply ContinuousLinearMap.ext
  intro v
  symm
  change (space J a).starProjection v = A (A.adjoint v)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨A.adjoint v, rfl⟩
  · rintro _ ⟨u, rfl⟩
    change ⟪v - A (A.adjoint v), A u⟫_ℂ = 0
    rw [inner_sub_left, ← A.adjoint_inner_left]
    exact sub_eq_zero.mpr ((J a).inner_map_map (A.adjoint v) u).symm

private def total : Submodule ℂ H.E := (⨆ a, space J a).topologicalClosure

private instance total_complete : CompleteSpace (total J) := by
  unfold total
  infer_instance

/-- The closed sum of the actual cell ranges, on the ambient Fock space. -/
def projection : Op H := (total J).starProjection

theorem project : Body.project (projection J) :=
  ⟨isSelfAdjoint_starProjection (total J), Submodule.isIdempotentElem_starProjection (total J)⟩

/-- The reserve acts as the strong sum of the cell projections on every vector. -/
theorem hasSum (h : Pairwise (fun a z => ∀ u v, ⟪J a u, J z v⟫_ℂ = 0)) (v : H.E) :
    HasSum (fun a => projector (J a) v) (projection J v) := by
  have hS : Pairwise (fun a z => space J a ⟂ space J z) := by
    intro a z haz
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    exact h haz u w
  exact (hasSum_projections (space J) hS v).congr_fun fun a =>
    DFunLike.congr_fun (projector_starProjection J a) v

theorem apart (h : Pairwise (fun a z => ∀ u v, ⟪J a u, J z v⟫_ℂ = 0)) :
    Pairwise (fun a z => projector (J a) * projector (J z) = 0) := by
  intro a z haz
  rw [projector_starProjection J, projector_starProjection J]
  have ho : space J a ⟂ space J z := by
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    exact h haz u w
  exact ho.starProjection_comp_starProjection

/-- If each cell lands in the shifted row sum, the reserve lies in that
same canonical projection. -/
theorem below (P : Op H) (hP : Body.project P) (h : ∀ a u, P (J a u) = J a u) :
    P * projection J = projection J := by
  have hi : IsIdempotentElem P := hP.2
  have hr : total J ≤ P.range := by
    apply Submodule.topologicalClosure_minimal
    · refine iSup_le fun a _ hw => ?_
      obtain ⟨u, rfl⟩ := hw
      exact ⟨J a u, h a u⟩
    · exact ContinuousLinearMap.IsIdempotentElem.isClosed_range hi
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u, hu⟩ := hr ((total J).starProjection_apply_mem v)
  change P (projection J v) = projection J v
  change P u = projection J v at hu
  rw [← hu]
  exact DFunLike.congr_fun hP.2 u

/-- A continuous semilinear map that sends each cell range into some cell
range preserves their closed sum. -/
theorem maps_total {σ : ℂ →+* ℂ} (T : H.E →SL[σ] H.E)
    (h : ∀ a u, ∃ z v, T (J a u) = J z v) {v : H.E} (hv : v ∈ total J) :
    T v ∈ total J := by
  have hm : total J ≤ (total J).comap T.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · refine iSup_le fun a _ hw => ?_
      obtain ⟨u, rfl⟩ := hw
      obtain ⟨z, w, hw⟩ := h a u
      change T (J a u) ∈ total J
      rw [hw]
      exact Submodule.le_topologicalClosure _ (le_iSup (space J) z ⟨w, rfl⟩)
    · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact hm hv

/-- The reserve reduces a bounded operator if both it and its adjoint
take individual cell ranges into the cell family. -/
theorem commutes (T : Op H)
    (h : ∀ a u, ∃ z v, T (J a u) = J z v)
    (hAdj : ∀ a u, ∃ z v, T.adjoint (J a u) = J z v) :
    Commute (projection J) T := by
  apply ContinuousLinearMap.ext
  intro v
  change (total J).starProjection (T v) = T ((total J).starProjection v)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (maps_total J T h ((total J).starProjection_apply_mem v))
  intro w hw
  rw [← map_sub, ← T.adjoint_inner_right]
  exact (total J).starProjection_inner_eq_zero v (T.adjoint w) (maps_total J T.adjoint hAdj hw)

/-- A pointwise disjoint pair of physical Fock reads gives orthogonal
vectors. The condition is imposed almost everywhere in each full
Lebesgue shell and for every spin string. -/
theorem inner_eq_zero {c : Constants} (x : Realized c) (u v : x.H.E)
    (h : ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n u k σ = 0 ∨ x.F.wave n v k σ = 0) : ⟪u,v⟫_ℂ = 0 := by
  rw [← (x.F.inner u v).tsum_eq]
  have he (n : ℕ) : sectorInner (x.F.wave n u) (x.F.wave n v) = 0 := by
    unfold sectorInner
    trans ∫ _ : Shell n, (0 : ℂ)
    · apply integral_congr_ae
      filter_upwards [h n] with k hk
      exact Finset.sum_eq_zero fun σ _ => by rcases hk σ with hs | hs <;> simp [hs]
    · simp
  simp only [he, tsum_zero]

end QG.Scalar.Binding.MovingReserveSum
