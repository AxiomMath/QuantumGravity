import QG.Scalar.Geometry.Spacetime.VerticalBoundarySmooth
import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments

/-! The extended comparison identifies the metric and scalar first jets on
its relative closure, including an attached section inside that closure. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

private theorem values_and_first_derivatives_of_eqOn_open {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : Four → Y} {U V : Set Four}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f V) (hg : ContDiffOn ℝ 1 g V)
    (hEq : EqOn f g (V ∩ U)) :
    ∀ p ∈ V ∩ closure U, f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p := by
  have hCl : V ∩ closure U ⊆ closure (V ∩ U) := by
    intro p hp
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨q,hq,hqU⟩ := mem_closure_iff_nhds.mp hp.2 _ (inter_mem hN (hV.mem_nhds hp.1))
    exact ⟨q,hq.1,⟨hq.2,hqU⟩⟩
  have hsub : V ∩ U ⊆ V ∩ closure U := inter_subset_inter_right _ subset_closure
  have hDer : EqOn (fderiv ℝ f) (fderiv ℝ g) (V ∩ U) := by
    intro p hp
    have he : f =ᶠ[𝓝 p] g := Filter.mem_of_superset ((hV.inter hU).mem_nhds hp) hEq
    exact he.fderiv_eq
  have hf' : ContinuousOn (fderiv ℝ f) V := fun p hp =>
    ((hf.contDiffAt (hV.mem_nhds hp)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hg' : ContinuousOn (fderiv ℝ g) V := fun p hp =>
    ((hg.contDiffAt (hV.mem_nhds hp)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hValue := hEq.of_subset_closure (hf.continuousOn.mono inter_subset_left)
    (hg.continuousOn.mono inter_subset_left) hsub hCl
  have hDerivative := hDer.of_subset_closure (hf'.mono inter_subset_left)
    (hg'.mono inter_subset_left) hsub hCl
  exact fun p hp => ⟨hValue hp,hDerivative hp⟩

private theorem metricPair_unit_entry (g : Tensor) (i j : Index) :
    metricPair g (unit4 i) (unit4 j) = g i j := by
  have hu (a b : Index) : coordinate a (unit4 b) = if a = b then 1 else 0 := by
    simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply, coordinate_apply]
      using congrFun (congrFun matrixOf_id a) b
  simp [metricPair, ← coordinate_apply, hu, mul_ite]

/-- A twice continuously differentiable extension of an identification gives
matching metric and scalar first jets on the relative closure in its domain.
The target jets are pulled back by the extended map before comparison. -/
theorem Identification.boundary_field_first_jets_of_extension {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B) {U : Set Four} (hU : IsOpen U)
    {H : Four → Four} (hH : ContDiffOn ℝ 2 H U) (hEq : EqOn H F.toFun (U ∩ F.source))
    (hAT : U ⊆ A.times ×ˢ univ) (hBT : MapsTo H U (B.times ×ˢ univ)) :
    ∀ p ∈ U ∩ closure F.source,
      A.metric p = pullMetric H B.metric p ∧
      fderiv ℝ A.metric p = fderiv ℝ (pullMetric H B.metric) p ∧
      A.scalar p = B.scalar (H p) ∧
      fderiv ℝ A.scalar p = fderiv ℝ (B.scalar ∘ H) p := by
  have hAm : ContDiffOn ℝ 1 A.metric U := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply ADM.contDiffAt_metric_iff.mpr
    intro i j
    exact (((hA.metric_smooth i j).of_le (by simp)).mono hAT).contDiffAt (hU.mem_nhds hp)
  have hBm : ContDiffOn ℝ 1 (pullMetric H B.metric) U := by
    intro p hp
    have hAt : ContDiffAt ℝ 1 B.metric (H p) := ADM.contDiffAt_metric_iff.mpr fun i j =>
      ((hB.metric_smooth i j).of_le (by simp)).contDiffAt
        ((hB.times_open.prod isOpen_univ).mem_nhds (hBT hp))
    exact (pullMetric_smoothAt (n := 1) (hH.contDiffAt (hU.mem_nhds hp)) hAt).contDiffWithinAt
  have hMetricEq : EqOn A.metric (pullMetric H B.metric) (U ∩ F.source) := by
    intro p hp
    have hG : H =ᶠ[𝓝 p] F.toFun := Filter.mem_of_superset ((hU.inter F.source_domain.isOpen).mem_nhds hp) hEq
    rw [pullMetric_eq,hEq hp,hG.fderiv_eq]
    ext i j
    rw [Matrix.of_apply, ← F.isometry p hp.2,metricPair_unit_entry]
  have hAφ : ContDiffOn ℝ 1 A.scalar U := (hA.scalar_smooth.of_le (by simp)).mono hAT
  have hBφ : ContDiffOn ℝ 1 (B.scalar ∘ H) U :=
    (hB.scalar_smooth.of_le (by simp)).comp (hH.of_le (by norm_num)) hBT
  have hScalarEq : EqOn A.scalar (B.scalar ∘ H) (U ∩ F.source) := fun p hp =>
    (F.carriesScalar p hp.2).trans (congrArg B.scalar (hEq hp).symm)
  have hMetric := values_and_first_derivatives_of_eqOn_open F.source_domain.isOpen hU hAm hBm hMetricEq
  have hScalar := values_and_first_derivatives_of_eqOn_open F.source_domain.isOpen hU hAφ hBφ hScalarEq
  exact fun p hp => ⟨(hMetric p hp).1,(hMetric p hp).2,hScalar p hp⟩

end QG.Scalar.Geometry
