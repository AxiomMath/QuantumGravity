import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularParseval
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularRadial
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereFields

/-! The scalar and tensor angular reads on the moved signed Green cut. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge tangentBlock)
open QG.Scalar.Barriers (modes project_mul_ttproject ttproject_mul_project ttproject_trace)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
open private metricPair_comm_of_symmetric from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation
open private FocusingTensorFiber.smul from QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}

private def stationFluxScalar (D : Diamond e b z) (v : Source) (p : ℝ × Space3) : ℝ :=
  v.2 (radialMap D.q (0,p.1) p.2)

private def stationFluxShear (D : Diamond e b z) (v : Source) (p : ℝ × Space3) : Mat3 :=
  tangentBlock D v.1 (0,p.1) p.2

private def stationFluxScaledScalar (D : Diamond e b z) (v : Source) (p : ℝ × Space3) : ℝ :=
  p.1 * stationFluxScalar D v p

private def stationFluxScaledShear (D : Diamond e b z) (v : Source) (p : ℝ × Space3) : Mat3 :=
  (c.kappa * p.1)⁻¹ • stationFluxShear D v p

/-- The installed radiative scalar or shear coefficient at the physical radius. -/
def stationFluxMode (D : Diamond e b z) (v : Source) (j : ModeIndex) (r : ℝ) : ℝ :=
  if j.type = .scalar then r * readScalar modes j (fun n => v.2 (radialMap D.q (0,r) n))
  else readTensor modes j (tangentBlock D v.1 (0,r)) / (c.kappa * r)

private theorem stationFluxMode_eq_angularRead (D : Diamond e b z) (v : Source) (j : ModeIndex) (r : ℝ) :
    stationFluxMode D v j r = stationFluxAngularRead
      (fun n => stationFluxScaledScalar D v (r,n)) (fun n => stationFluxScaledShear D v (r,n)) j := by
  by_cases hj : j.type = .scalar
  · simp only [stationFluxMode, stationFluxAngularRead, hj, ite_true, readScalar,
      stationFluxScaledScalar, stationFluxScalar, mul_assoc, integral_const_mul]
  · simp only [stationFluxMode, stationFluxAngularRead, hj, ite_false, readTensor,
      stationFluxScaledShear, stationFluxShear, QG.Geometry.dot3_scale, integral_const_mul, div_eq_inv_mul]

private def stationFluxRadii (D : Diamond e b z) : Set ℝ := (fun r => ((0 : ℝ),r)) ⁻¹' D.patch

private theorem stationFluxRadii_open (D : Diamond e b z) : IsOpen (stationFluxRadii D) :=
  D.chart.1.preimage (continuous_const.prodMk continuous_id)

private theorem stationFluxCut_regular (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ r ∈ stationFluxRadii D, ∀ n : Angle,
        ContDiffAt ℝ 2 (stationFluxScalar D v) (r,n.val) ∧
        ContDiffAt ℝ 2 (stationFluxShear D v) (r,n.val) ∧
        FocusingTensorFiber n (stationFluxShear D v (r,n.val)) := by
  intro D J R A hR hA ξ v hGauge hBondi r hr n
  have ha : (0,r) ∈ D.patch := hr
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hp := (P.seedRicciPhysicalPatch_geometry hχ hz (radialMap D.q (0,r) n.val)).2
    ⟨(0,r),ha,n.val,hn,rfl⟩
  obtain ⟨_,_,_,hMetric,hScalar,hSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  have hNear := (SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz).mem_nhds hp
  let cut (p : ℝ × Space3) : QuotientPoint × Space3 := ((0,p.1),p.2)
  have hCut : ContDiffAt ℝ 2 cut (r,n.val) :=
    (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
  have hq := ((D.chart.2.2.1 2).1.contDiffAt (D.chart.1.mem_nhds ha)).comp (r,n.val)
    (contDiffAt_const.prodMk contDiffAt_fst)
  have hRay : ContDiffAt ℝ 2 (fun p : ℝ × Space3 => radialMap D.q (0,p.1) p.2) (r,n.val) :=
    hq.fst.prodMk (hq.snd.smul contDiffAt_snd)
  have hV : ContDiffAt ℝ 2 v.1 (radialMap D.q (0,r) n.val) :=
    QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr fun i j =>
      ((hMetric i j).of_le (by simp)).contDiffAt hNear
  let E := (Matrix.ofLinearEquiv ℝ : (Axis → Axis → ℝ) ≃ₗ[ℝ] Mat3).toContinuousLinearEquiv
  have hBlock (i j : Axis) : ContDiffAt ℝ 2 (fun p => stationFluxShear D v p i j) (r,n.val) := by
    have h := (seedSphere_block_contDiffAt D v.1 (p := ((0,r),n.val)) ha hV i j).comp (r,n.val) hCut
    have hMul := (contDiffAt_fst.pow 2).mul h
    apply hMul.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((stationFluxRadii_open D).mem_nhds hr)] with p hp'
    have hr' : p.1 ≠ 0 := (D.chart.2.2.2 _ hp').2.1.ne'
    simp [cut, seedSphereBlock, stationFluxShear, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr')]
  have hMatrix : ContDiffAt ℝ 2 (stationFluxShear D v) (r,n.val) := by
    have h : ContDiffAt ℝ 2 (fun p i j => stationFluxShear D v p i j) (r,n.val) :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hBlock i j
    exact E.contDiff.contDiffAt.comp (r,n.val) h
  have hTT := seedSphere_tangentBlock_tt D v.1 ha hn (hSym _ hp) hBondi
  refine ⟨((hScalar.of_le (by simp)).contDiffAt hNear).comp (r,n.val) hRay, hMatrix, ?_⟩
  refine ⟨?_, ?_, ?_, (hBondi (0,r) ha n.val hn).2.2⟩
  · ext i j
    simp only [stationFluxShear, transpose_apply, QG.Canonical.Null.tangentBlock, Matrix.of_apply]
    exact metricPair_comm_of_symmetric (hSym _ hp) _ _
  · rw [stationFluxShear, ← hTT, project_mul_ttproject _ hn]
  · rw [stationFluxShear, ← hTT, ttproject_mul_project _ hn]

private theorem stationFluxCut_scaled_regular (D : Diamond e b z) (v : Source)
    {r : ℝ} (hr : r ∈ stationFluxRadii D) (n : Angle)
    (h : ContDiffAt ℝ 2 (stationFluxScalar D v) (r,n.val) ∧
      ContDiffAt ℝ 2 (stationFluxShear D v) (r,n.val) ∧
      FocusingTensorFiber n (stationFluxShear D v (r,n.val))) :
    ContDiffAt ℝ 2 (stationFluxScaledScalar D v) (r,n.val) ∧
      ContDiffAt ℝ 2 (stationFluxScaledShear D v) (r,n.val) ∧
      FocusingTensorFiber n (stationFluxScaledShear D v (r,n.val)) := by
  have hr' : r ≠ 0 := (D.chart.2.2.2 _ hr).2.1.ne'
  exact ⟨contDiffAt_fst.mul h.1,
    ((contDiffAt_const.mul contDiffAt_fst).inv (mul_ne_zero (QG.Geometry.kappa_pos c).ne' hr')).smul h.2.1,
    FocusingTensorFiber.smul h.2.2 _⟩

end QG.Scalar.Laboratory
