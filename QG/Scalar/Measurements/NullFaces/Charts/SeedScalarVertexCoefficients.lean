import QG.Scalar.Measurements.NullFaces.Charts.FaceScalarVertexCoefficients
import QG.Scalar.Measurements.NullFaces.Charts.SeedArealVertex
import QG.Scalar.Measurements.NullFaces.Charts.SeedLowPolarConstraint
import QG.Scalar.Measurements.NullFaces.Charts.FaceLowPolarTip

/-! The central jets and dipole coefficient on the original seed chart. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol
open private seedUpper_sliceR seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private angularSliceDeriv radialSliceDeriv radial_angular_comm
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- First and second radial derivatives of the actual scalar partials on
an original regular seed vertex. -/
theorem SeedDiamondRawInputs.scalarVertexCoefficients {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {u : ℝ} (hu : u ∈ D.U) :
    let F r := radialSliceDeriv D.fields.φ (u,r)
    let U r := angularSliceDeriv D.fields.φ (u,r)
    let p u := angularSliceDeriv D.fields.φ (u,0)
    deriv F 0 = 4/3 * deriv p u ∧ deriv U 0 = deriv p u ∧
      deriv (deriv U) 0 = 4/3 * deriv (deriv p) u ∧
      deriv (deriv F) 0 = 2 * deriv (deriv p) u - c.gamma/12 * (p u)^3 := by
  let P := D.U ×ˢ D.S
  let f := radialSliceDeriv D.fields.φ
  let w := angularSliceDeriv D.fields.φ
  let p u := w (u,0)
  have hP : IsOpen P := D.open_u.prod D.open_s
  have hZero : (0 : ℝ) ∈ D.S := D.arc ⟨le_rfl,D.rim_pos.le⟩
  have hNear : (u,0) ∈ P := ⟨hu,hZero⟩
  obtain ⟨hw,hf⟩ := seedUpper_sliceSmooth hP D.fields.smooth.2.2
  have hFirst (a : ℝ) (ha : a ∈ D.U) :
      3 * radialSliceDeriv f (a,0) = 4 * radialSliceDeriv w (a,0) ∧
      2 * radialSliceDeriv (radialSliceDeriv f) (a,0) =
        3 * radialSliceDeriv (radialSliceDeriv w) (a,0) - (2/3) *
          deriv (deriv (fun r => D.fields.k (a,r))) 0 * f (a,0) := by
    have ha₀ : (a,0) ∈ P := ⟨ha,hZero⟩
    let F r := f (a,r)
    let U r := w (a,r)
    let K r := D.fields.k (a,r)
    let V r := D.fields.V (a,r)
    have hLine : ContDiff ℝ ∞ (fun s : ℝ => (a,s)) := contDiff_const.prodMk contDiff_id
    have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ (a,r) ∈ P := by
      have h := hLine.continuous.continuousAt.tendsto.eventually (hP.mem_nhds ha₀)
      exact (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
        (h.filter_mono nhdsWithin_le_nhds)
    have hF : ContDiffAt ℝ ∞ F 0 := (hf.contDiffAt (hP.mem_nhds ha₀)).comp 0 hLine.contDiffAt
    have hU : ContDiffAt ℝ ∞ U 0 := (hw.contDiffAt (hP.mem_nhds ha₀)).comp 0 hLine.contDiffAt
    have hK : ContDiffAt ℝ ∞ K 0 :=
      (D.fields.smooth.1.contDiffAt (hP.mem_nhds ha₀)).comp 0 hLine.contDiffAt
    have hV : ContDiffAt ℝ ∞ V 0 :=
      (D.fields.smooth.2.1.contDiffAt (hP.mem_nhds ha₀)).comp 0 hLine.contDiffAt
    have hVert := D.vertexScalarJet hχ hz ha
    obtain ⟨hK0,hV0⟩ := (D.fields.vertex a ha).2.2.2
    have hV' : deriv V =ᶠ[𝓝[>] (0 : ℝ)] K := by
      filter_upwards [hPos] with r hr
      exact (D.fields.radialEinstein (a,r) hr.2 hr.1).deriv
    have hWave : (fun r => 2 * (r * U r + r^2 * deriv U r)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r => r * (K r * F r) + V r * F r + (r * V r) * deriv F r) := by
      filter_upwards [hPos] with r hr
      have h := D.scalarWave hχ hz hr.2 hr.1
      change 2 * (U r + r * deriv U r) = K r * F r + V r * (deriv F r + F r/r) at h
      field_simp [hr.1.ne'] at h
      linear_combination h
    exact faceScalarVertex_coefficients hF hU hK hV hK0 hVert.2.1 hV0 hV' hWave
  have hAt (v : ℝ) (hv : v ∈ D.U) : radialSliceDeriv w (v,0) = deriv p v := by
    rw [radial_angular_comm
      ((D.fields.smooth.2.2.contDiffAt (hP.mem_nhds ⟨hv,hZero⟩)).of_le (by simp))]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [D.open_u.mem_nhds hv] with v hv
    exact (D.vertexScalarJet hχ hz hv).1
  have hJet₁ : (fun a => radialSliceDeriv f (a,0)) =ᶠ[𝓝 u]
      fun a => 4/3 * deriv p a := by
    filter_upwards [D.open_u.mem_nhds hu] with a ha
    have h := (hFirst a ha).1
    rw [hAt a ha] at h
    linarith only [h]
  have hMixed : radialSliceDeriv w =ᶠ[𝓝 (u,0)] angularSliceDeriv f := by
    filter_upwards [hP.mem_nhds hNear] with q hq
    exact radial_angular_comm ((D.fields.smooth.2.2.contDiffAt (hP.mem_nhds hq)).of_le (by simp))
  have hJet₂ : radialSliceDeriv (radialSliceDeriv w) (u,0) = 4/3 * deriv (deriv p) u := by
    have hLine : Tendsto (fun r : ℝ => (u,r)) (𝓝 0) (𝓝 (u,0)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have h := (hMixed.comp_tendsto hLine).deriv_eq
    change radialSliceDeriv (radialSliceDeriv w) (u,0) =
      radialSliceDeriv (angularSliceDeriv f) (u,0) at h
    rw [h,radial_angular_comm ((hf.contDiffAt (hP.mem_nhds hNear)).of_le (by simp))]
    change deriv (fun a => radialSliceDeriv f (a,0)) u = _
    rw [hJet₁.deriv_eq]
    have hp : ContDiffAt ℝ ∞ p u := (hw.contDiffAt (hP.mem_nhds hNear)).comp u
      (contDiffAt_id.prodMk contDiffAt_const)
    exact (((hp.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt.const_mul
      (4/3 : ℝ)).deriv
  have h := (hFirst u hu).2
  have hVert := D.vertexScalarJet hχ hz hu
  change f (u,0) = p u ∧ deriv (fun r => D.fields.k (u,r)) 0 = 0 ∧
    deriv (deriv (fun r => D.fields.k (u,r))) 0 = c.gamma/4*(p u)^2 at hVert
  rw [hJet₂,hVert.1,hVert.2.2] at h
  refine ⟨hJet₁.eq_of_nhds,hAt u hu,hJet₂,?_⟩
  change radialSliceDeriv (radialSliceDeriv f) (u,0) = _
  linear_combination h / 2

end QG.Scalar.Laboratory
