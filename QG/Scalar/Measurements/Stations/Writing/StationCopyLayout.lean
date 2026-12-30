import QG.Scalar.Laboratory.Dials.DialOrderedSector
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthSpace

/-! Arrange the independent angular copies in one physical screen. -/

noncomputable section

open QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Each copy uses the common embedding on its angular space and a
separate embedding on the orthogonal residual. -/
theorem stationCopyLayout {ι : Type}
    (E : Option ι → (QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen))
    (hE : ∀ i j, i ≠ j → ∀ u v, ⟪E i u, E j v⟫_ℂ = 0)
    (V : ι → Submodule ℂ RealFrameAmbient) [∀ i, CompleteSpace (V i)]
    (hv : ∀ i, V i ≤ QG.Scalar.Laboratory.dialScreen) (ho : Pairwise fun i j => V i ⟂ V j) :
    ∃ B : ι → (QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen),
      (∀ i j, i ≠ j → ∀ u v, ⟪B i u, B j v⟫_ℂ = 0) ∧
      (∀ i (u : QG.Scalar.Laboratory.dialScreen), (u : RealFrameAmbient) ∈ V i → B i u = E none u) ∧
      ∀ i (u : QG.Scalar.Laboratory.dialScreen), ‖B i u - E none u‖ ≤
        2*‖(u : RealFrameAmbient) - (V i).starProjection (u : RealFrameAmbient)‖ := by
  let project (i : ι) : QG.Scalar.Laboratory.dialScreen →ₗ[ℂ] QG.Scalar.Laboratory.dialScreen :=
    ((V i).starProjection.toLinearMap.comp QG.Scalar.Laboratory.dialScreen.subtype).codRestrict QG.Scalar.Laboratory.dialScreen
      fun u => hv i ((V i).starProjection_apply_mem (u : RealFrameAmbient))
  let residual (i : ι) : QG.Scalar.Laboratory.dialScreen →ₗ[ℂ] QG.Scalar.Laboratory.dialScreen := LinearMap.id - project i
  have hProject (i : ι) (u : QG.Scalar.Laboratory.dialScreen) : (project i u : RealFrameAmbient) ∈ V i :=
    (V i).starProjection_apply_mem _
  have hResidual (i : ι) (u : QG.Scalar.Laboratory.dialScreen) : (residual i u : RealFrameAmbient) ∈ (V i)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := V i) _
  have hDecompose (i : ι) (u : QG.Scalar.Laboratory.dialScreen) : project i u + residual i u = u := by
    change project i u + (u - project i u) = u
    abel
  let F (i : ι) : QG.Scalar.Laboratory.dialScreen →ₗ[ℂ] QG.Scalar.Laboratory.dialScreen :=
    (E none).toLinearMap.comp (project i) + (E (some i)).toLinearMap.comp (residual i)
  have hInner (i j : ι) (u v : QG.Scalar.Laboratory.dialScreen) :
      ⟪F i u, F j v⟫_ℂ =
        ⟪project i u, project j v⟫_ℂ + ⟪E (some i) (residual i u), E (some j) (residual j v)⟫_ℂ := by
    simp only [F, LinearMap.add_apply, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      inner_add_left, inner_add_right, LinearIsometry.inner_map_map,
      hE none (some j) (by simp), hE (some i) none (by simp), add_zero, zero_add]
  have hGram (i : ι) (u v : QG.Scalar.Laboratory.dialScreen) : ⟪F i u, F i v⟫_ℂ = ⟪u, v⟫_ℂ := by
    have hPR : ⟪project i u, residual i v⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hProject i u) (hResidual i v)
    have hRP : ⟪residual i u, project i v⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (hProject i v) (hResidual i u)
    calc
      _ = ⟪project i u, project i v⟫_ℂ + ⟪residual i u, residual i v⟫_ℂ := by
        simpa only [LinearIsometry.inner_map_map] using hInner i i u v
      _ = ⟪project i u + residual i u, project i v + residual i v⟫_ℂ := by
        simp only [inner_add_left, inner_add_right, hPR, hRP, add_zero, zero_add]
      _ = _ := by rw [hDecompose i u, hDecompose i v]
  let B (i : ι) : QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen := (F i).isometryOfInner (hGram i)
  have hB (i : ι) (u : QG.Scalar.Laboratory.dialScreen) :
      B i u = E none (project i u) + E (some i) (residual i u) := rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j hij u v
    change ⟪F i u, F j v⟫_ℂ = 0
    have hne : some i ≠ some j := fun h => hij (Option.some.inj h)
    rw [hInner i j u v, hE _ _ hne, add_zero]
    exact (ho hij).inner_eq (hProject i u) (hProject j v)
  · intro i u hu
    have hp : project i u = u := Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hu)
    have hr : residual i u = 0 := by
      change u - project i u = 0
      rw [hp, sub_self]
    rw [hB, hp, hr, map_zero, add_zero]
  · intro i u
    have hAdd := map_add (E none) (project i u) (residual i u)
    rw [hDecompose] at hAdd
    have hDifference : B i u - E none u = E (some i) (residual i u) - E none (residual i u) := by
      rw [hB, hAdd]
      abel
    rw [hDifference]
    change ‖E (some i) (residual i u) - E none (residual i u)‖ ≤ 2 * ‖residual i u‖
    simpa only [LinearIsometry.norm_map, two_mul] using
      norm_sub_le (E (some i) (residual i u)) (E none (residual i u))

end QG.Scalar.Measurements.Stations
