import QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

/-! Exact trace and tangent identities for the affine shape rate. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.ScalarModel.Null Metric
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private shape_at_positive_radius from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation
open private project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option maxHeartbeats 450000 in
/-- The normalized shape has a trace-free logarithmic rate on the original
two-dimensional tangent screen, including at nonzero signed amplitudes. -/
theorem affineShape_traceFree_tangent {g : Metric4} {U : Rays} (n : Angle) {t : ℝ}
    (hMetric : ∀ᶠ s in 𝓝 t, (g (U n.val s)).IsSymm)
    (hR : ∀ᶠ s in 𝓝 t, 0 < radiusSq g U s n.val)
    (hC : DifferentiableAt ℝ (shape g U n.val) t) :
    let C := shape g U n.val
    let B := (C t)⁻¹ * deriv C t
    B.trace = 0 ∧ Project n.val * B = B ∧ B * Project n.val = B := by
  intro C B
  let P := Project n.val
  let D := deriv C t
  have hNear : ∀ᶠ s in 𝓝 t, (C s).IsSymm ∧ P * C s = C s + P - 1 ∧ (C s).det = 1 :=
    hMetric.mp (hR.mono fun _ hr hs => shape_at_positive_radius n hs hr)
  have hAt := hNear.self_of_nhds
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  let entry (i j : Axis) : Mat3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  let F (s : ℝ) := C (t+s)
  have hV : QG.Geometry.MatVariation F D := by
    intro i j
    have ht : HasDerivAt (fun s => t+s) 1 0 := (hasDerivAt_id' 0).const_add t
    have hc := (entry i j).hasFDerivAt.comp_hasDerivAt t hC.hasDerivAt
    have hc' : HasDerivAt (fun r => C r i j) (D i j) (t + 0) := by
      rw [add_zero]
      exact hc
    simpa only [Function.comp_def, one_smul] using hc'.scomp 0 ht
  have hF₀ : F 0 = C t := by simp [F]
  have hFNear : ∀ᶠ s in 𝓝 0, (F s).IsSymm ∧ P * F s = F s + P - 1 ∧ (F s).det = 1 := by
    have hCont : ContinuousAt (fun s : ℝ => t+s) 0 := continuousAt_const.add continuousAt_id
    have h := hCont.eventually (show ∀ᶠ s in 𝓝 (t+0),
      (C s).IsSymm ∧ P * C s = C s + P - 1 ∧ (C s).det = 1 by rw [add_zero]; exact hNear)
    exact h
  have hTraceD : (D * (C t)⁻¹).trace = 0 := by
    have hp : 0 < (F 0).det := by rw [hF₀,hAt.2.2]; exact zero_lt_one
    have h := hV.det hp
    rw [hF₀,hAt.2.2,mul_one] at h
    exact (h.congr_of_eventuallyEq (hFNear.mono fun _ hs => hs.2.2.symm)).unique
      (hasDerivAt_const _ _)
  have hTrace : B.trace = 0 := (Matrix.trace_mul_comm _ _).trans hTraceD
  have hPD : P * D = D := by
    ext i j
    have hLeft : HasDerivAt (fun s => (P * F s) i j) ((P * D) i j) 0 := by
      simpa only [zero_mul,zero_add] using ((QG.Geometry.MatVariation.const P).mul hV) i j
    have hNear' : (fun s => ((P * F s) i j)) =ᶠ[𝓝 0]
        fun s => F s i j + P i j - (1 : Mat3) i j :=
      hFNear.mono fun _ hs => congrArg (fun M : Mat3 => M i j) hs.2.1
    exact (hLeft.congr_of_eventuallyEq hNear'.symm).unique (((hV i j).add_const _).sub_const _)
  have hDS : D.IsSymm := by
    ext i j
    have hNear' : (fun s => F s j i) =ᶠ[𝓝 0] fun s => F s i j :=
      hFNear.mono fun _ hs => hs.1.apply i j
    exact ((hV j i).congr_of_eventuallyEq hNear'.symm).unique (hV i j)
  have hPS := project_transpose n.val (mem_sphere_zero_iff_norm.mp n.property)
  have hDP : D * P = D := by
    simpa only [Matrix.transpose_mul,hDS.eq,hPS,P] using congrArg Matrix.transpose hPD
  have hPC : P * C t = C t * P := by
    have h := congrArg Matrix.transpose hAt.2.1
    rw [Matrix.transpose_mul,hAt.1.eq,show Pᵀ = P from hPS,
      Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_one,hAt.1.eq,
      show Pᵀ = P from hPS] at h
    exact hAt.2.1.trans h.symm
  have hu : IsUnit (C t).det := hAt.2.2 ▸ isUnit_one
  have hPI : P * (C t)⁻¹ = (C t)⁻¹ * P := by
    calc
      P * (C t)⁻¹ = ((C t)⁻¹ * C t) * P * (C t)⁻¹ := by
        rw [nonsing_inv_mul _ hu,one_mul]
      _ = (C t)⁻¹ * (C t * P) * (C t)⁻¹ := by rw [Matrix.mul_assoc _ (C t) P]
      _ = (C t)⁻¹ * P := by
        rw [← hPC,Matrix.mul_assoc _ (P * C t),Matrix.mul_assoc P,mul_nonsing_inv _ hu,mul_one]
  refine ⟨hTrace,?_,?_⟩
  · change P * ((C t)⁻¹ * D) = (C t)⁻¹ * D
    rw [← Matrix.mul_assoc,hPI,Matrix.mul_assoc,hPD]
  · change ((C t)⁻¹ * D) * P = (C t)⁻¹ * D
    rw [Matrix.mul_assoc,hDP]

end QG.Scalar.Laboratory
