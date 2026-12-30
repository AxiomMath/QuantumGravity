import QG.Scalar.Geometry.Radial.Evolution.RadialAffineLinearity
import QG.Scalar.Geometry.Radial.Regularity.RadialRateContinuity

/-! Strong time continuity on completed phase from the screened dense core. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private generatorCoreCoordinates dense_generatorCoreCoordinates
  from QG.Scalar.Geometry.Radial.Evolution.RadialGeneratorLoss

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Projection to the screened input extends strong continuity of any
uniformly bounded realization of the literal order-six ADM rate from
smooth inputs to all completed phase inputs. -/
theorem radial_completed_orderSix_operator_continuousOn (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (B : ℝ → Phase →L[ℝ] Phase) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ t ∈ K, ‖B t‖ ≤ C)
    (hCore : ∀ t ∈ K, ∀ w : smoothEnergies, B t (coordinates 7 w) =
      coordinates 6 (radialCompletedRate A t w))
    (z : Phase) : ContinuousOn (fun t => B t ((projectToFree z : freeSpace) : Phase)) K := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let u := projectToFree z
  let d := ε / (4 * (C+1))
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨_, ⟨w,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp (dense_generatorCoreCoordinates 7 u) d hd
  change dist (u : Phase) (coordinates 7 w) < d at hw
  have hDist : ‖(u : Phase) - coordinates 7 w‖ < d := by
    simpa only [dist_eq_norm] using hw
  have hApprox (s : ℝ) (hs : s ∈ K) :
      dist (B s (u : Phase)) (B s (coordinates 7 w)) < ε/4 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      _ ≤ (C+1) * ‖(u : Phase) - coordinates 7 w‖ :=
        ((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hB s hs).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
      _ < (C+1)*d := mul_lt_mul_of_pos_left hDist (by positivity)
      _ = ε/4 := by dsimp only [d]; field_simp
  let F (s : ℝ) := coordinates 6 (radialCompletedRate A s w)
  have hF : ContinuousAt F t := radial_affine_phase_rate_continuousAt A t w w.property F
    (.of_forall fun s => ⟨coordinates_mem_freeSpace_of_order ((radialCompletedRate A s w).property 6),
      radial_completed_rate_spec A s w⟩)
  obtain ⟨η,hη,hNear⟩ := Metric.continuousAt_iff.mp hF (ε/2) (half_pos hε)
  refine ⟨η,hη,fun s hs hst => ?_⟩
  have hMid : dist (B s (coordinates 7 w)) (B t (coordinates 7 w)) < ε/2 := by
    rw [hCore s hs, hCore t ht]
    exact hNear hst
  have hEnd := hApprox t ht
  rw [dist_comm] at hEnd
  change dist (B s (u : Phase)) (B t (u : Phase)) < ε
  calc
    _ ≤ dist (B s (u : Phase)) (B s (coordinates 7 w)) +
        dist (B s (coordinates 7 w)) (B t (u : Phase)) := dist_triangle _ _ _
    _ ≤ dist (B s (u : Phase)) (B s (coordinates 7 w)) +
        (dist (B s (coordinates 7 w)) (B t (coordinates 7 w)) +
          dist (B t (coordinates 7 w)) (B t (u : Phase))) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith only [hApprox s hs,hEnd,hMid]

/-- A bounded realization can be chosen on the full phase to be strongly
continuous on the compact date set and to preserve its smooth-core values. -/
theorem radial_completed_orderSix_continuous_operator (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∃ B : ℝ → Phase →L[ℝ] Phase,
      (∀ t ∈ K, ‖B t‖ ≤ C ∧ ∀ w : smoothEnergies,
        B t (coordinates 7 w) = coordinates 6 (radialCompletedRate A t w)) ∧
      ∀ z : Phase, ContinuousOn (fun t => B t z) K := by
  obtain ⟨C,hC,B,hB⟩ := radial_completed_rate_operator A hK (by decide : 6 ≤ 6)
  let P : Phase →L[ℝ] Phase := freeSpace.subtypeL ∘L projectToFree
  refine ⟨C*‖P‖, mul_nonneg hC P.opNorm_nonneg, fun t => B t ∘L P, fun t ht => ?_,
    fun z => radial_completed_orderSix_operator_continuousOn A B hC
      (fun t ht => (hB t ht).1) (fun t ht => (hB t ht).2) z⟩
  refine ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hB t ht).1 P.opNorm_nonneg), fun w => ?_⟩
  change B t (freeProjection (coordinates 7 w)) = _
  rw [freeProjection_eq_of_mem (coordinates_mem_freeSpace_of_order (w.property 7))]
  exact (hB t ht).2 w

end QG.Scalar.Geometry.Dirichlet
