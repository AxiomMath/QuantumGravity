import QG.Scalar.Measurements.Area.Traces.Matched
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFourierJets

/-! Matched skies for the independent annular probes of the whole-cone pairing. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Canonical.FlatCone
open private flatCone_metric_block flatBlock freeMetricEntry
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular

theorem annular_domain (c : Constants) {z : Amp} (hz : Annular z) :
    ∃ V, MetricDomain (metric c z) V := by
  obtain ⟨A,hA,hO,h0⟩ := _root_.mem_nhds_iff.mp (flatCone_metric_regular c hz)
  refine ⟨A ×ˢ univ, ?_,hO.prod isOpen_univ,fun _ => ⟨h0,mem_univ _⟩,?_,
    fun p hp => (hA hp.1 p.2).1,fun p hp => (hA hp.1 p.2).2.1.ne_zero⟩
  · funext p
    rw [flatCone_metric_block,zero_smul,add_zero]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [flatBlock,assemble]
  intro i j
  apply contDiffOn_infty.mpr
  intro m
  simp_rw [flatCone_metric_block]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (contDiff_const.add
      (contDiff_fst.mul ((freeMetricEntry_contDiff c hz i j m).comp contDiff_snd))).contDiffOn

theorem annular_rays (c : Constants) (I : Band) {z : Amp} (hz : Annular z) :
    ∃ U, RaysAt c I z U := by
  obtain ⟨V,h⟩ := annular_domain c hz
  obtain ⟨E,r,e⟩ := h.vertex (2*I.center,0)
  exact ⟨rays (metric c z) (2*I.center,0) E, rays_vacuum h e,
    matched h e,fun _ => affine_rays h e⟩

end QG.Scalar.Measurements.Area.Sky
