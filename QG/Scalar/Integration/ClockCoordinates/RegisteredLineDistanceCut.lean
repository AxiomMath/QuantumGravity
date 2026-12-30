import QG.Scalar.Integration.Propagation.RegisteredSpatialGraph

/-! The installed spatial distance operator preserves the simultaneous finite cuts. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields

set_option autoImplicit false

/-- The graph value of the spatial distance on the simultaneous finite particle
and rounded-energy cut belongs to that same cut. -/
theorem lineDistanceCut_graph
    {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : g.a = (roundedObservable c).spectral S)
    (j : ℕ) (L : Spectrum x.H) (hL : Guard.distance g j L)
    (N : ℕ) (v : x.H.E) (hvC : particleCut S N v = v) (hvR : roundedCut S c N v = v) :
    ∃ y, Graph L.operator v y ∧ particleCut S N y = y ∧ roundedCut S c N y = y := by
  let O := outsideDistance S c j N
  let T := spatialPairBlock S c j N
  have hOC : particleCut S N (O v) = O v := by
    have h := DFunLike.congr_fun
      (outsideDistance_commute_number S c j N (B := Set.Iic (N : ℝ)) measurableSet_Iic).symm.eq v
    change particleCut S N (O v) = O (particleCut S N v) at h
    rwa [hvC] at h
  have hOR : roundedCut S c N (O v) = O v := by
    have h := DFunLike.congr_fun
      (outsideDistance_commute_rounded S c j N (B := Set.Iic (N : ℝ)) measurableSet_Iic).symm.eq v
    change roundedCut S c N (O v) = O (roundedCut S c N v) at h
    rwa [hvR] at h
  have hTC : particleCut S N (T v) = T v := by
    have h := congrArg ContinuousLinearMap.adjoint (spatialPairBlock_consistent S c j N N le_rfl)
    change (T.comp (particleCut S N)).adjoint = T.adjoint at h
    rw [ContinuousLinearMap.adjoint_comp, (particleCut_star S N).adjoint_eq,
      (spatialPairBlock_positive S c j N).isSelfAdjoint.adjoint_eq] at h
    exact DFunLike.congr_fun h v
  have hTR : roundedCut S c N (T v) = T v := by
    have h := DFunLike.congr_fun
      (spatialPairBlock_commute S c j N (B := Set.Iic (N : ℝ)) measurableSet_Iic).symm.eq v
    change roundedCut S c N (T v) = T (roundedCut S c N v) at h
    rwa [hvR] at h
  refine ⟨O v + T v, RegisteredQuiet.spatial_graph g S hF ha j L hL N v hvC hvR, ?_, ?_⟩
  · rw [map_add, hOC, hTC]
  · rw [map_add, hOR, hTR]

end QG.Scalar.Integration.RegisteredClockBlocks
