import QG.Scalar.Fields.Peierls.WaitAuxiliaryActionBridge
import QG.Scalar.Geometry.Dirichlet.TensorRateCandidates

/-! The strong flat-chart decomposition of the spatial tensors of a
restored variation after the free fields have been identified. -/

noncomputable section

open MeasureTheory Matrix
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private exists_conformalRate spatialTensorL2_sub
  from QG.Scalar.Geometry.Dirichlet.TensorRateCandidates
open private traceFree_isSymm traceFree_isTraceless from QG.Scalar.Geometry.Dirichlet.MetricTTEquation

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

/-- Flat gauge makes the metric trace-free part TT, so equality of the
flat projections identifies the free metric entries pointwise. -/
theorem restoredSlice_freeMetric_of_projection (c : Constants) {v : Amp} (hv : SmoothEnergy v)
    {A : Metric3} (hA : MatSmooth 1 A) (hSymm : ∀ x, (A x).IsSymm)
    (hDiv : ∀ i x, (∑ j, partialD (fun r => traceFree (A r) i j) j x) = 0)
    (hA2 : ∀ i j, MemLp (fun x => traceFree (A x) i j) 2 volume)
    (hQ2 : ∀ i j, MemLp (fun x => c.kappa * position v (tt i j) x) 2 volume)
    (hProjection : spatialTT.starProjection (spatialTensorL2 (fun x => traceFree (A x)) hA2) =
      spatialTT.starProjection (spatialTensorL2
        (fun x => Matrix.of fun i j => c.kappa * position v (tt i j) x) hQ2)) :
    ∀ x i j, traceFree (A x) i j = c.kappa * position v (tt i j) x := by
  let B : Metric3 := fun x => traceFree (A x)
  let Q : Metric3 := fun x => Matrix.of fun i j => c.kappa * position v (tt i j) x
  have hBS (x : Space3) : (B x).IsSymm := traceFree_isSymm (hSymm x)
  have hB : SpatialTT B := by
    refine ⟨fun i j => (hA i j).sub ((contDiff_const.mul (ContDiff.sum fun k _ => hA k k)).div_const _),
      hA2, hBS, fun x => traceFree_isTraceless (A x), ?_⟩
    intro i x
    have he (j : Axis) : (fun r => B r j i) = (fun r => B r i j) :=
      funext fun r => (hBS r).apply i j
    simp only [he]
    exact hDiv i x
  have hQ : SpatialTT Q := by
    refine ⟨fun i j => contDiff_const.mul ((Energy.position_smooth hv (tt i j)).of_le (by simp)), hQ2, ?_, ?_, ?_⟩
    · intro x
      exact Matrix.IsSymm.ext fun i j =>
        congrArg (c.kappa * ·) (congrFun (Energy.tensor_fields_symm hv j i).1 x)
    · intro x
      change (∑ i, c.kappa * position v (tt i i) x) = 0
      rw [← Finset.mul_sum, position_tt_trace hv x, mul_zero]
    · intro j x
      change (∑ i, partialD (fun r => c.kappa * position v (tt i j) r) i x) = 0
      have hd (i : Axis) : partialD (fun r => c.kappa * position v (tt i j) r) i x =
          c.kappa * partialD (position v (tt i j)) i x := by
        unfold partialD
        rw [fderiv_const_mul ((Energy.position_smooth hv (tt i j)).differentiable (by simp) x)]
        rfl
      simp_rw [hd, ← Finset.mul_sum, (free_transverse hv).2.1 j x, mul_zero]
  have he : spatialTensorL2 B hA2 = spatialTensorL2 Q hQ2 := by
    change spatialTT.starProjection (spatialTensorL2 B hA2) =
      spatialTT.starProjection (spatialTensorL2 Q hQ2) at hProjection
    rwa [Submodule.starProjection_eq_self_iff.mpr (spatialTensorL2_weakTT hB),
      Submodule.starProjection_eq_self_iff.mpr (spatialTensorL2_weakTT hQ)] at hProjection
  intro x i j
  have hae := (spatialTensorL2_ae hA2 i j).symm.trans
    ((congrArg (fun a : TensorL2 => (a (i,j) : Function3)) he).eventuallyEq.trans
      (spatialTensorL2_ae hQ2 i j))
  exact congrFun (Measure.eq_of_ae_eq hae (hB.smooth i j).continuous (hQ.smooth i j).continuous) x

/-- A restored metric whose trace-free part is its free position and a
trace-free momentum with the prescribed flat TT projection are realized
by the strong conformal and longitudinal slots of a single chart. -/
theorem restoredSlice_exists_auxiliary (c : Constants) {v : Amp} (hv : SmoothEnergy v)
    {A P : Metric3} (hA : ∀ i j, SpatialLpJets 2 3 (fun x => A x i j))
    (hP : ∀ i j, SpatialLpJets 2 2 (fun x => P x i j))
    (hSymm : ∀ x, (P x).IsSymm) (hTrace : ∀ x, (P x).trace = 0)
    (hFreeMetric : ∀ x i j, traceFree (A x) i j = c.kappa * position v (tt i j) x)
    (hProjection : let F : Metric3 := fun x => Matrix.of fun i j => c.kappa⁻¹ * velocity v (tt i j) x
      ∀ (hF : ∀ i j, MemLp (fun x => F x i j) 2 volume),
        spatialTT.starProjection (spatialTensorL2 P (fun i j => (hP i j).value)) =
          spatialTensorL2 F hF)
    (lapse : ScalarCompletion 2) (shift : VectorField 2) :
    ∃ w : Auxiliary 2, w.2 = (lapse,shift) ∧
      (∀ x, candidateRayMetricRate c v w x = A x) ∧
      ∀ x, candidateRayMomentumRate c v w x = P x := by
  obtain ⟨u,hu⟩ := exists_conformalRate hA
  let F : Metric3 := fun x => Matrix.of fun i j => c.kappa⁻¹ * velocity v (tt i j) x
  let D : Metric3 := fun x => P x - F x
  have hF (i j : Axis) : SpatialLpJets 2 2 (fun x => F x i j) :=
    (show SpatialLpJets 2 2 (velocity v (tt i j)) from
      ⟨velocity_smooth_order hv (tt i j), fun l _ => (free_spatial_jets hv (tt i j) l).2.2⟩).scale _
  have hD (i j : Axis) : SpatialLpJets 2 2 (fun x => D x i j) := (hP i j).sub (hF i j)
  have hFT : SpatialTT F := velocity_spatialTT hv _
  have hDT (x : Space3) : (D x).trace = 0 := by
    rw [show D x = P x - F x from rfl, Matrix.trace_sub, hTrace x, hFT.trace x, sub_zero]
  have hProj : spatialTT.starProjection (spatialTensorL2 D (fun i j => (hD i j).value)) = 0 := by
    rw [spatialTensorL2_sub (fun i j => (hP i j).value) hFT.squareIntegrable, map_sub,
      hProjection hFT.squareIntegrable, Submodule.starProjection_eq_self_iff.mpr (spatialTensorL2_weakTT hFT), sub_self]
  obtain ⟨Y,hY⟩ := exists_vectorField_of_longitudinal (fun i j => (hD i j).smooth)
    (fun i j => (hD i j).mem) (fun x => (hSymm x).sub (hFT.symmetric x)) hDT hProj
  let w : Auxiliary 2 := ((u,Y),lapse,shift)
  refine ⟨w,rfl,fun x => ?_,fun x => ?_⟩
  · ext i j
    have h := hFreeMetric x i j
    change A x i j - kr i j * (A x).trace / 3 = _ at h
    change scalarValue x u * kr i j + c.kappa * position v (tt i j) x = _
    rw [hu x]
    linarith
  · ext i j
    change velocity v (tt i j) x / c.kappa +
      longitudinal (fun k s => scalarValue s (vectorComponent k Y)) i j x = _
    rw [hY i j x]
    change velocity v (tt i j) x / c.kappa + (P x i j - c.kappa⁻¹ * velocity v (tt i j) x) = _
    rw [div_eq_inv_mul]
    ring

end QG.Scalar.Fields
