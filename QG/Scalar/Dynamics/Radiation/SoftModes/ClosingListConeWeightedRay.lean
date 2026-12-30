import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListConeFrameEnd
import QG.Scalar.Dynamics.Radiation.Counting.LargeConeWeightedFields
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy

/-! The strong stationary graph agrees with the weighted solution near the origin of a label ray. -/

noncomputable section

open Filter
open scoped Topology ENNReal

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The weighted constraints, energy and end frame hold along the strong stationary ray. -/
theorem cone_weighted_ray {c : Constants} (A : ConeFrame c) (B : StationaryEnergy c) (z : Label) :
    ∀ᶠ t : ℝ in 𝓝 0,
      let y := t • coordinates 2 (energyData c z)
      let q : FieldInput := (y,B.w y)
      let p := einsteinSolve c (t • z)
      realizeAux (B.w y) = weightedLift c (t • z) ∧
      B.e y = adm c p ∧ Constraints c (t • z) p ∧ RegularPotential p ∧ potentialNorm p < ∞ ∧
      FrameAtEnd (metric c (t • z) p) (A.F q) (A.e q) (piTensor c (t • z) p) := by
  let y (t : ℝ) : Phase := t • coordinates 2 (energyData c z)
  let b (t : ℝ) : FieldInput × FreeData 5 := ((y t, B.w (y t)), includeLabel 5 (t • z))
  have hz : X 2 (energyData c z) := CarrierLabels.smoothLabels c z 2
  have hCoord (t : ℝ) : coordinates 2 (energyData c (t • z)) = y t := by
    rw [energyData_smul, coordinates_smul t hz]
  have hBall : ∀ᶠ t : ℝ in 𝓝 0, inBall B.radius (energyData c (t • z)) := by
    have hlt : |(0 : ℝ)| * xNorm 2 (energyData c z) < B.radius := by simpa using B.positive
    filter_upwards [((continuous_abs.mul continuous_const).continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds hlt)] with t ht
    rw [energyData_smul]
    exact ⟨x_smul t hz, (xNorm_smul t hz).trans_lt ht⟩
  have hLabel : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
  have hLabelLim : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) :=
    hLabel.tendsto' 0 0 (zero_smul ℝ z)
  have hData : Continuous (fun t : ℝ => includeLabel 5 (t • z)) :=
    (includeLabel 5).continuous.comp hLabel
  have hData0 : includeLabel 5 ((0 : ℝ) • z) = 0 := by simp
  have hDataLim : Tendsto (fun t : ℝ => includeLabel 5 (t • z)) (𝓝 0) (𝓝 0) :=
    hData.tendsto' 0 0 hData0
  have hy : Continuous y := continuous_id.smul continuous_const
  have hGraph : ContinuousAt B.w (y 0) := by
    have hy0 : y 0 = 0 := zero_smul ℝ _
    rw [hy0]
    exact (B.graph_analytic 0 (Metric.mem_ball_self B.positive)).continuousAt
  have hPair : ContinuousAt b 0 :=
    (hy.continuousAt.prodMk (hGraph.comp hy.continuousAt)).prodMk hData.continuousAt
  have hb0 : b 0 = 0 := by simp [b, y, B.graph_zero]
  have hPairLim : Tendsto b (𝓝 0) (𝓝 0) := hb0 ▸ hPair.tendsto
  obtain ⟨r, hr, hrChart, hWeighted⟩ := weightedLift_agrees_stationaryClass B.stationaryBranch
  filter_upwards [hBall, hLabelLim.eventually (smallData_nhds hr),
    hDataLim.eventually ((einsteinGerm c 5).near le_rfl (show (0 : ℝ) < 1 by norm_num)),
    hPairLim.eventually (cone_frame_end A)] with t ht hs hNear hFrame
  have hLift : realizeAux (B.w (coordinates 2 (energyData c (t • z)))) = weightedLift c (t • z) :=
    (hWeighted (t • z) hs ht).1
  have hEnergy : B.e (y t) = adm c (einsteinSolve c (t • z)) := by
    simpa only [hCoord t, Chart.energy, (einstein_bounds c).solution] using
      B.agrees (t • z) (smallData_mono hrChart hs) ht
  obtain ⟨hRegular, hNorm, hConstraints⟩ := hNear (t • z) rfl
  have hMetric : coneMetric c (b t).1 = metric c (t • z) (einsteinSolve c (t • z)) := by
    change coneMetric c (y t, B.w (y t)) = _
    rw [← hCoord t]
    exact (cone_weighted_fields hLift).1
  have hLiftRay : realizeAux (B.w (y t)) = weightedLift c (t • z) := by
    simpa only [hCoord t] using hLift
  exact ⟨hLiftRay, hEnergy, hConstraints, hRegular, hNorm.trans ENNReal.ofReal_lt_top,
    hFrame (t • z) rfl hMetric⟩

end QG.Scalar.Dynamics.Radiation
