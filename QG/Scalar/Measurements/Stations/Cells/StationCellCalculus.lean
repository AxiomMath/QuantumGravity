import QG.Scalar.Measurements.Stations.Cells.StationCellGlue
import QG.Scalar.Measurements.Stations.Cells.StationCellLocal
import QG.Scalar.Measurements.Stations.Cells.StationCellPrimitive
import QG.Scalar.Measurements.Stations.Cells.StationCellRegular
import QG.Scalar.Measurements.Stations.Cells.StationCellSpatial

/-! Analytic dependence on cell parameters with smooth spatial data. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U : Set P} {f : P → ℝ → ℝ}

/-- Each spatial derivative of a jointly analytic coefficient is an
analytic map to the continuous functions on the whole closed cell. -/
theorem StationCellRegular.of_analytic
    (h : AnalyticOnNhd ℝ (fun z : P × ℝ => f z.1 z.2) (U ×ˢ StationCellInterval)) :
    StationCellRegular U f := by
  refine ⟨fun p hp x hx => ?_,?_⟩
  · exact ((h (p,x) ⟨hp,hx⟩).fun_comp (f := fun z : ℝ => (p,z))
      (analyticAt_const.prod analyticAt_id)).contDiffAt
  intro k
  let D (z : P × ℝ) := iteratedDeriv k (f z.1) z.2
  have hD (p : P) (hp : p ∈ U) (x : StationCellInterval) : AnalyticAt ℝ D (p,x.val) :=
    stationCellSpatial (h (p,x.val) ⟨hp,x.property⟩) k
  let G (p : P) (x : StationCellInterval) := D (p,x.val)
  refine ⟨fun p => ContinuousMap.mkD (G p) 0,?_,?_⟩
  · intro p hp
    exact stationCellGlue fun x =>
      stationCellLocal (f := D) Subtype.val continuous_subtype_val x (hD p hp x)
  intro p hp x
  have hG : Continuous (G p) := continuous_iff_continuousAt.mpr fun y =>
    (hD p hp y).continuousAt.comp (f := fun z : StationCellInterval => (p,z.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  exact ContinuousMap.mkD_apply_of_continuous hG

/-- Taking primitives never differentiates the fixed spatial bumps in
the parameters. At positive spatial orders use the original integrand. -/
theorem StationCellRegular.primitive (hf : StationCellRegular U f) :
    StationCellRegular U (fun p x => ∫ y in (-(1/2:ℝ))..x, f p y) := by
  refine ⟨fun p hp x hx => (stationCellPrimitive_smooth (hf.1 p hp) x hx).1,?_⟩
  intro k
  cases k with
  | zero =>
    obtain ⟨F,hF,he⟩ := hf.2 0
    exact stationCellPrimitive f F hF he
  | succ k =>
    obtain ⟨F,hF,he⟩ := hf.2 k
    exact ⟨F,hF,fun p hp x => (he p hp x).trans
      ((stationCellPrimitive_smooth (hf.1 p hp) x x.property).2 k).symm⟩

/-- Endpoint evaluation on an open parameter set recovers the actual
scalar integral as an analytic function. -/
theorem StationCellRegular.integral (hf : StationCellRegular U f) (hU : IsOpen U) :
    AnalyticOnNhd ℝ (fun p => ∫ y in (-(1/2:ℝ))..(1/2), f p y) U := by
  obtain ⟨F,hF,he⟩ := hf.primitive.2 0
  let x : StationCellInterval := ⟨1/2,right_mem_Icc.mpr (by norm_num)⟩
  let L : C(StationCellInterval,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  intro p hp
  apply ((L.analyticAt (F p)).comp (hF _ hp)).congr
  filter_upwards [hU.mem_nhds hp] with q hq
  exact he q hq x

end QG.Scalar.Measurements.Stations
