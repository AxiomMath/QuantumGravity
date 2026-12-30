import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciRadial
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

/-! Stereographic coordinates for the original curved seed and its Bondi variation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel.Null QG.Scalar.Fields
open QG.ScalarModel hiding angularPair
open QG.Canonical.Null (Diamond Bondi)
open QG.Scalar.Geometry.Gauge (coordinate jacobian pullMetric pullMetric_eq)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Geometry (pullMetric_smoothAt)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius sphereFactor sphereFactor_pos stereo angularPair stereo_norm
  stereoTangent stereoTangent_orth stereoTangent_inner stereoChart_smooth stereoChart_deriv
  areal_det_unit from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_rotation flatRicci_chart_point flatRicci_directions
  flatRicci_screen flatRicci_screen_apply flatRicci_screen_trace flatRicci_tangent_zero
  flatBondiVariation flatRicci_variation_congr from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatFaceMetricBilinear flatFaceMetricBilinear_apply flatFaceAxisExpansion
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private metricPair_scale_left from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedRicci_chart_smooth {q : QuotientPoint → QuotientPoint}
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} (hq : ContDiffAt ℝ 3 q (base p)) :
    ContDiffAt ℝ 3 (flatRicci_chart q O) p :=
  (flatRicci_rotation O).contDiff.contDiffAt.comp p (stereoChart_smooth hq)

theorem seedRicci_chart_derivative {q : QuotientPoint → QuotientPoint}
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four}
    (hq : ContDiffAt ℝ 3 q (base p)) (i : Index) :
    fderiv ℝ (flatRicci_chart q O) p (unit4 i) =
      polarFrame q (base p) (O (stereo p)) (flatRicci_directions i) (O (stereoTangent i p)) := by
  have hq' := hq.differentiableAt (by norm_num)
  have hC := (flatRicci_rotation O).hasFDerivAt.comp p
    ((stereoChart_smooth hq).differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℝ ((flatRicci_rotation O) ∘ _) p (unit4 i) = _
  rw [hC.fderiv, ContinuousLinearMap.comp_apply, stereoChart_deriv hq']
  have hRad : (fun a => radialMap q a (O (stereo p))) =
      (flatRicci_rotation O) ∘ (fun a => radialMap q a (stereo p)) := by
    funext a
    change ((q a).1,(q a).2 • O (stereo p)) = ((q a).1,O ((q a).2 • stereo p))
    rw [map_smul]
  have hRay (n : Space3) : DifferentiableAt ℝ (radialMap q · n) (base p) :=
    hq'.fst.prodMk (hq'.snd.smul_const n)
  simp only [polarFrame, hRad, map_add, ((flatRicci_rotation O).hasFDerivAt.comp
    (base p) (hRay (stereo p)).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  change (0, O ((q (base p)).2 • (stereoTangent i p -
    ⟪stereo p,stereoTangent i p⟫_ℝ • stereo p))) =
    (0,(q (base p)).2 • (O (stereoTangent i p) -
      ⟪O (stereo p),O (stereoTangent i p)⟫_ℝ • O (stereo p)))
  rw [map_smul,map_sub,map_smul,O.inner_map_map]

private def seedRicciArealMetric (D : Diamond e b z) : Metric4 :=
  facePastArealMetric (fun a => -D.k a) (fun a => D.k a * (D.V a / a.2))

theorem SeedDiamondRawInputs.seedRicci_chart_metric
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} :
    let D := P.realize hχ hz
    base p ∈ D.patch → pullMetric (flatRicci_chart D.q O) D.g p = seedRicciArealMetric D p := by
  intro D hp
  let n := O (stereo p)
  let t (i : Index) := O (stereoTangent i p)
  have hn : ‖n‖ = 1 := by simpa [n] using stereo_norm p
  have hnt (i) : ⟪n,t i⟫_ℝ = 0 := by
    dsimp only [n,t]
    rw [O.inner_map_map,stereoTangent_orth]
  have htt (i j) : ⟪t i,t j⟫_ℝ = angularPair p i j := by
    dsimp only [t]
    rw [O.inner_map_map,stereoTangent_inner]
  have hFrame := seedRicci_chart_derivative O
    ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hp))
  ext i j
  simp only [pullMetric_eq,Matrix.of_apply,hFrame,flatRicci_chart_point]
  change metricPair (D.g (radialMap D.q (base p) n))
    (polarFrame D.q (base p) n (flatRicci_directions i) (t i))
    (polarFrame D.q (base p) n (flatRicci_directions j) (t j)) = _
  rw [QG.Canonical.Null.Diamond.g,((D.chart.2.2.2 (base p) hp).2.2.2.2 n hn).2,hnt,hnt,htt]
  fin_cases i <;> fin_cases j <;>
    simp [flatRicci_directions,seedRicciArealMetric,facePastArealMetric,angularPair,radius,base]

private theorem SeedDiamondRawInputs.seedRicci_chart_bondi
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (v : Metric4) {p : Four} :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q O
    let K := pullMetric Y v
    base p ∈ D.patch → Bondi D v → (v (Y p)).IsSymm →
      (K p).IsSymm ∧ K p 1 1 = 0 ∧ K p 1 2 = 0 ∧ K p 1 3 = 0 ∧
        K p 2 2 + K p 3 3 = 0 := by
  intro D Y K hp hBondi hSym
  let n := O (stereo p)
  let F := flatRicci_screen ((D.q (base p)).2) n
  let G := v (Y p)
  let l := polarFrame D.q (base p) n (0,1) 0
  have hn : ‖n‖ = 1 := by simpa [n] using stereo_norm p
  have hYP : Y p = radialMap D.q (base p) n := flatRicci_chart_point D.q O p
  have hF (w : Space3) : polarFrame D.q (base p) n 0 w = F w := by
    simp [F,polarFrame,flatRicci_screen_apply]
  have hFrame := seedRicci_chart_derivative O
    ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hp))
  have hD₁ : fderiv ℝ Y p (unit4 1) = l := by
    dsimp only [Y,l]
    rw [hFrame,flatRicci_tangent_zero p 1 (Or.inr rfl),map_zero]
    rfl
  have hDA (i : Index) (hi : i = 2 ∨ i = 3) :
      fderiv ℝ Y p (unit4 i) = F (O (stereoTangent i p)) := by
    dsimp only [Y]
    rw [hFrame, ← hF]
    rcases hi with rfl | rfl <;> rfl
  obtain ⟨hNull,hMixed,hTrace⟩ := hBondi (base p) hp n hn
  have hNull' : metricPair G l l = 0 := by
    dsimp only [G]
    rw [hYP]
    exact hNull
  have hMixAxis (i : Axis) : metricPair G l (F (axis i)) = 0 := by
    dsimp only [G]
    rw [hYP, ← hF]
    exact hMixed i
  have hMix (w : Space3) : metricPair G l (F w) = 0 := by
    let L := (flatFaceMetricBilinear G l).comp F
    rw [← flatFaceMetricBilinear_apply]
    change L w = 0
    rw [← flatFaceAxisExpansion w, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,show L (axis i) = metricPair G l (F (axis i)) from
        flatFaceMetricBilinear_apply _ _ _,hMixAxis,smul_zero]
  have hTrace' : (∑ i : Axis, metricPair G (F (axis i)) (F (axis i))) = 0 := by
    dsimp only [G]
    rw [hYP]
    simpa only [QG.Canonical.Null.tangentBlock,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,hF] using hTrace
  let t := O (stereoTangent 2 p)
  let u := O (stereoTangent 3 p)
  let s := Real.sqrt (sphereFactor p)
  have hs : 0 < s := Real.sqrt_pos.2 (sphereFactor_pos p)
  have hss : s^2 = sphereFactor p := Real.sq_sqrt (sphereFactor_pos p).le
  have hnt : ⟪n,t⟫_ℝ = 0 := by
    dsimp only [n,t]
    rw [O.inner_map_map,stereoTangent_orth]
  have hnu : ⟪n,u⟫_ℝ = 0 := by
    dsimp only [n,u]
    rw [O.inner_map_map,stereoTangent_orth]
  have htu : ⟪t,u⟫_ℝ = 0 := by
    dsimp only [t,u]
    rw [O.inner_map_map,stereoTangent_inner]
    norm_num [angularPair]
  have ht : ⟪t,t⟫_ℝ = s^2 := by
    dsimp only [t]
    rw [O.inner_map_map,stereoTangent_inner,hss]
    norm_num [angularPair]
  have hu : ⟪u,u⟫_ℝ = s^2 := by
    dsimp only [u]
    rw [O.inner_map_map,stereoTangent_inner,hss]
    norm_num [angularPair]
  have hAngularTrace : metricPair G (F t) (F t) + metricPair G (F u) (F u) = 0 :=
    flatRicci_screen_trace G (D.q (base p)).2 hs hn hnt hnu htu ht hu hTrace'
  have hK (i j : Index) : K p i j =
      metricPair G (fderiv ℝ Y p (unit4 i)) (fderiv ℝ Y p (unit4 j)) := by
    rw [show K p = pullMetric Y v p from rfl,pullMetric_eq,Matrix.of_apply]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (pullMetric Y v p)ᵀ = pullMetric Y v p
    simp only [pullMetric,Matrix.transpose_mul,Matrix.transpose_transpose,hSym.eq,Matrix.mul_assoc]
  · rw [hK,hD₁,hNull']
  · rw [hK,hD₁,hDA 2 (Or.inl rfl),hMix]
  · rw [hK,hD₁,hDA 3 (Or.inr rfl),hMix]
  · rw [hK,hK,hDA 2 (Or.inl rfl),hDA 3 (Or.inr rfl)]
    exact hAngularTrace

end QG.Scalar.Laboratory
