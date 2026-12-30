import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOpticalShape
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOpticalContraction
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingAffineShape

/-! The physical affine expansion law from the regular screen Jacobi equation. -/

noncomputable section

open Filter Matrix Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Geometry (MatVariation)
open private project_mul_self project_trace from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private shape_at_positive_radius from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

/-- Convert the oriented Jacobi determinant into the physical area expansion
on a neighbourhood of the affine date. -/
theorem affineJacobi_physicalExpansion {R : ℝ → ℝ} {M V : ℝ → Mat3} {t : ℝ}
    (hMatch : R =ᶠ[𝓝 t] fun s => Real.sqrt (M s).det)
    (hDiff : ∀ᶠ s in 𝓝 t, 0 < (M s).det ∧ MatVariation (fun q => M (s+q)) (V s)) :
    (fun s => 2 * deriv R s / R s) =ᶠ[𝓝 t] fun s => (V s * (M s)⁻¹).trace := by
  filter_upwards [hMatch.eventually_nhds, hDiff] with s hs hM
  have hMatch' : R =ᶠ[𝓝 s] fun u => Real.sqrt (M u).det := hs
  have hDet : 0 < (M (s+0)).det := by simpa only [add_zero] using hM.1
  have h0 := affineJacobi_radius_expansion hM.2 hDet
  let Q (q : ℝ) := Real.sqrt (M (s+q)).det
  have hQd : DifferentiableAt ℝ Q 0 := ((hM.2.det hDet).sqrt hDet.ne').differentiableAt
  have hTime : HasDerivAt (fun u => u-s) 1 s := (hasDerivAt_id' s).sub_const s
  have hQd' : HasDerivAt Q (deriv Q 0) (s-s) := by simpa only [sub_self] using hQd.hasDerivAt
  have hR := HasDerivAt.scomp (h := fun u : ℝ => u-s) s hQd' hTime
  have hDer : deriv (fun u => Real.sqrt (M u).det) s = deriv Q 0 := by
    have hId (u : ℝ) : s + (u-s) = u := by ring
    simpa only [Function.comp_def, Q, hId, one_smul] using hR.deriv
  change 2 * deriv R s / R s = _
  rw [hMatch'.deriv_eq, hDer, hMatch'.self_of_nhds]
  simpa only [add_zero, Q] using h0

/-- The trace Riccati equation yields the original optical expansion
when the projected Jacobi matrix has the physical padded Gram law,
rates, and tidal trace. The affine date is unchanged. -/
theorem originalOpticalExpansion_of_screenJacobi {g : Metric4} {U : Rays}
    (n : Angle) {t : ℝ} {M V : ℝ → Mat3} {T : Mat3}
    (hMetric : ∀ᶠ s in 𝓝 t, (g (U n.val s)).IsSymm)
    (hR : ∀ᶠ s in 𝓝 t, 0 < radiusSq g U s n.val)
    (hC : DifferentiableAt ℝ (shape g U n.val) t)
    (hM : ∀ᶠ s in 𝓝 t, 0 < (M s).det ∧ MatVariation (fun q => M (s+q)) (V s))
    (hV : MatVariation (fun q => V (t+q)) (T * M t))
    (hTrace : T.trace = -metricPair (ricci g (U n.val t)) (deriv (U n.val) t) (deriv (U n.val) t))
    (hDet : (fun s => Real.sqrt (radiusSq g U s n.val)) =ᶠ[𝓝 t] fun s => Real.sqrt (M s).det)
    (hGram : let R := fun s => Real.sqrt (radiusSq g U s n.val)
      (M t)ᵀ * M t = (R t)^2 • (shape g U n.val t * Project n.val) + (1-Project n.val))
    (hRate : let R := fun s => Real.sqrt (radiusSq g U s n.val)
      (2 : ℝ) • ((M t)ᵀ * V t) =
      (2 * R t * deriv R t) • (shape g U n.val t * Project n.val) +
        (R t)^2 • deriv (shape g U n.val) t) :
    OriginalOpticalExpansion g U n.val t := by
  let R (s : ℝ) := Real.sqrt (radiusSq g U s n.val)
  let C := shape g U n.val
  let θ (s : ℝ) := 2 * deriv R s / R s
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hRpos : 0 < R t := Real.sqrt_pos.mpr hR.self_of_nhds
  have hMt : IsUnit (M t).det := isUnit_iff_ne_zero.mpr hM.self_of_nhds.1.ne'
  have hDetC : (C t).det = 1 := (shape_at_positive_radius n hMetric.self_of_nhds hR.self_of_nhds).2.2
  have hCt : IsUnit (C t).det := hDetC ▸ isUnit_one
  obtain ⟨hZero,hL,hRt⟩ := affineShape_traceFree_tangent n hMetric hR hC
  have hSquare := affineJacobi_opticalShape hMt hCt hRpos (project_mul_self _ hn)
    (project_trace _ hn) hGram hRate hL hRt hZero
  have hEq := affineJacobi_physicalExpansion hDet hM
  have hLocal : (fun q => θ (t+q)) =ᶠ[𝓝 0] fun q => (V (t+q) * (M (t+q))⁻¹).trace := by
    have hc' : ContinuousAt (fun q : ℝ => t+q) 0 := continuousAt_const.add continuousAt_id
    have hc : Tendsto (fun q : ℝ => t+q) (𝓝 0) (𝓝 t) := by
      simpa only [add_zero] using hc'.tendsto
    exact hc.eventually hEq
  have hVar : MatVariation (fun q => V (t+q)) (T * M (t+0)) := by simpa only [add_zero] using hV
  have hPos : 0 < (M (t+0)).det := by simpa only [add_zero] using hM.self_of_nhds.1
  have hMat : MatVariation (fun q => M (t+q)) (V (t+0)) := by
    simpa only [add_zero] using hM.self_of_nhds.2
  have hTraceRate := (affineJacobi_traceRiccati hMat hVar hPos).congr_of_eventuallyEq hLocal
  simp only [add_zero, hSquare, hTrace] at hTraceRate
  have hTime : HasDerivAt (fun s => s-t) 1 t := (hasDerivAt_id' t).sub_const t
  have h := HasDerivAt.scomp_of_eq (h := fun s : ℝ => s-t) t hTraceRate hTime (sub_self t).symm
  unfold OriginalOpticalExpansion
  change HasDerivAt θ _ t
  have hId (s : ℝ) : t + (s-t) = s := by ring
  simp only [Function.comp_def, hId, one_smul] at h
  apply h.congr_deriv
  change _ = -(θ t)^2 / 2 -
    metricPair (ricci g (U n.val t)) (deriv (U n.val) t) (deriv (U n.val) t) -
    ((C t)⁻¹ * deriv C t * (C t)⁻¹ * deriv C t).trace / 4
  simp only [Matrix.mul_assoc]
  ring

end QG.Scalar.Laboratory
