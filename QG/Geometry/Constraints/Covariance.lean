import QG.Geometry.Constraints.RadialTransport
import QG.Geometry.Constraints.ChargeRotation
import QG.Geometry.Hamiltonian.VertexFields

/-! The common domain in `sp:I:cl:cov`. The radius, uniqueness ball and estimates are
chosen before the spatial transformation. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

structure ReductionBall (c : Constants) where
  radius : ℝ
  ball : ℝ
  bound : ℝ
  positive : 0 < radius ∧ 0 < ball ∧ 0 < bound
  reduced : ∀ Z, ‖Z‖ < radius → (readData Z).IsTT →
    ReducedAt c (einsteinGerm c 5).solve (einsteinGauge c 5).correction
      (einsteinGauge c 5).op ball bound Z

theorem reduction_ball (c : Constants) : Nonempty (ReductionBall c) := by
  obtain ⟨r, ρ, K, hr, hρ, hK, h⟩ := weighted_reduction c
  exact ⟨⟨r, ρ, K, ⟨hr, hρ, hK⟩, h⟩⟩

variable {c : Constants}

namespace SpatialSimilarity
variable (T : SpatialSimilarity)

theorem weighted_common (D : ReductionBall c) {Z : FreeData 5} (ht : (readData Z).IsTT)
    (hz : ‖Z‖ < D.radius) (hz' : ‖T.rotateData 5 Z‖ < D.radius) :
    let S := einsteinGerm c 5
    let G := einsteinGauge c 5
    S.solve (T.rotateData 5 Z) = T.rotatePotential 5 (S.solve Z) ∧
    G.correction (T.rotateData 5 Z) = T.rotatePotential 5 (G.correction Z) ∧
    S.energy (T.rotateData 5 Z) = T.length * S.energy Z ∧
    (readData (T.rotateData 5 Z)).momentum3 = T.length • T.rotation (readData Z).momentum3 := by
  intro S G
  have he := T.solve_common c ht
    (fun t h => (D.reduced _ (ray_norm_lt hz h) (tt_smul ht t)).solution)
    (fun t h => (D.reduced _ (ray_norm_lt hz' h) (tt_smul (T.rotateData_tt ht) t)).solution)
  refine ⟨he, ?_, ?_, T.momentum_weighted _⟩
  · have h := D.reduced _ hz ht
    have hp := T.preserves_weighted h.constraints ((h.preserves _).mpr rfl)
    rw [← he] at hp
    exact (((D.reduced _ hz' (T.rotateData_tt ht)).preserves _).mp hp).symm
  · change adm c (readPotential ((einsteinGerm c 5).solve (T.rotateData 5 Z))) = _
    rw [he, T.read_rotatePotential]
    exact T.adm_potentials c (readPotential_smooth _).1

theorem chart_common {C : Chart c} (h : ChartBounds C) {z : Label}
    (hz : smallData C.radius z) (hz' : smallData C.radius (T.act z)) :
    C.solve (T.act z) = T.potentials (C.solve z) ∧
    ScalarModel.metric c (T.act z) (C.solve (T.act z)) = T.metric (ScalarModel.metric c z (C.solve z)) ∧
    piTensor c (T.act z) (C.solve (T.act z)) = T.length⁻¹ • T.metric (piTensor c z (C.solve z)) ∧
    C.energy (T.act z) = T.length * C.energy z ∧
    momentum3 (T.act z) = T.length • T.rotation (momentum3 z) := by
  have he := T.solve_chart h hz hz'
  have hr := (C.branch z hz).1
  refine ⟨he, ?_, ?_, ?_, T.momentum_act z⟩
  · change (fields (T.act z)).metric c (C.solve (T.act z)) = _
    rw [T.fields_act, he, T.data_metric]
    rfl
  · change (fields (T.act z)).momentum c (C.solve (T.act z)) = _
    rw [T.fields_act, he, T.data_momentum _ _ _ (fun i => (hr.2.1 i 1).differentiable one_ne_zero)]
    rfl
  · rw [Chart.energy, he]
    exact T.adm_potentials c (hr.1 2)

theorem gauge_common (D : ReductionBall c) {z : Label}
    (hz : smallData D.radius z) (hz' : smallData D.radius (T.act z)) :
    multipliers c (T.act z) = T.potentials (multipliers c z) := by
  have ht : (readData (includeLabel 5 z)).IsTT := by rw [readData_include]; exact fields_tt z
  have he := (T.weighted_common D ht (smallData_include hz)
    (by rw [T.rotateData_label]; exact smallData_include hz')).2.1
  rw [T.rotateData_label] at he
  exact (congrArg readPotential he).trans (T.read_rotatePotential _)

theorem energy_coeff (C : Chart c) (z : Label) (n : ℕ) :
    rayCoeff n (fun t : ℝ => C.energy (t • T.act z)) =
      T.length * rayCoeff n (fun t : ℝ => C.energy (t • z)) := by
  rw [← rayCoeff_scale]
  apply rayCoeff_congr
  have ha := (einsteinGerm c 5).agrees C le_rfl (rayLabel z)
  have hb := (einsteinGerm c 5).agrees C le_rfl (rayLabel (T.act z))
  let A := einsteinChart c
  have hA : ChartBounds A := einstein_bounds c
  filter_upwards [smallData_plane (rayLabel z) A.radii.1,
    smallData_plane (rayLabel (T.act z)) A.radii.1, ha, hb] with t ht ht' he he'
  simp only [rayLabel_apply] at he he'
  have hg (u : Label) : A.solve u = einsteinSolve c u := congrFun hA.solution u
  have h := (T.chart_common hA (z := t • z) ht (by rw [map_smul]; exact ht')).2.2.2.1
  rw [map_smul, Chart.energy, Chart.energy, hg, hg] at h
  rw [Chart.energy, Chart.energy, ← he, ← he']
  exact h

end SpatialSimilarity
end QG.Geometry
