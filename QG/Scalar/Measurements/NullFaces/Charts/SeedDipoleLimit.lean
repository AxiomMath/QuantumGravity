import QG.Scalar.Measurements.NullFaces.Charts.SeedScalarVertexCoefficients

/-! The original dipole pivot divided by the fifth power of the areal
radius, including its one-sided value at the characteristic vertex. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol
open private seedUpper_sliceR seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The fifth-order coefficient of the canonical dipole determinant on
the original signed incoming face. -/
theorem SeedDiamondRawInputs.realize_dipole_tip_limit {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z) :
    let p u := angularSliceDeriv D.fields.φ (u,0)
    Tendsto (fun r => QG.Canonical.Null.lowW (D.realize hχ hz) r / r^5) (𝓝[>] (0 : ℝ))
      (𝓝 (-p 0 * deriv (deriv p) 0 / 15 + c.gamma * (p 0)^4 / 30 +
        4 * (deriv p 0)^2 / 45)) := by
  let A := D.realize hχ hz
  let P := D.U ×ˢ D.S
  let f := radialSliceDeriv D.fields.φ
  let u := angularSliceDeriv D.fields.φ
  let F r := f (0,r)
  let U r := u (0,r)
  let K r := D.fields.k (0,r)
  let V r := D.fields.V (0,r)
  let W := QG.Canonical.Null.lowW A
  let p t := u (t,0)
  have hP : IsOpen P := D.open_u.prod D.open_s
  have hAt : (0,0) ∈ P := ⟨D.zero_u,D.arc ⟨le_rfl,D.rim_pos.le⟩⟩
  have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 D.rim := by
    have hRim : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ D.rim := Iic_mem_nhds D.rim_pos
    exact (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      (hRim.filter_mono nhdsWithin_le_nhds)
  obtain ⟨hu,hf⟩ := seedUpper_sliceSmooth hP D.fields.smooth.2.2
  have hLine : ContDiff ℝ ∞ (fun r : ℝ => ((0 : ℝ),r)) := contDiff_const.prodMk contDiff_id
  have hF : ContDiffAt ℝ ∞ F 0 := (hf.contDiffAt (hP.mem_nhds hAt)).comp 0 hLine.contDiffAt
  have hU : ContDiffAt ℝ ∞ U 0 := (hu.contDiffAt (hP.mem_nhds hAt)).comp 0 hLine.contDiffAt
  have hK : ContDiffAt ℝ ∞ K 0 :=
    (D.fields.smooth.1.contDiffAt (hP.mem_nhds hAt)).comp 0 hLine.contDiffAt
  have hV : ContDiffAt ℝ ∞ V 0 :=
    (D.fields.smooth.2.1.contDiffAt (hP.mem_nhds hAt)).comp 0 hLine.contDiffAt
  have hVertex := D.vertexScalarJet hχ hz D.zero_u
  change F 0 = p 0 ∧ deriv K 0 = 0 ∧ deriv (deriv K) 0 = c.gamma/4*(p 0)^2 at hVertex
  obtain ⟨hK0,_⟩ := (D.fields.vertex 0 D.zero_u).2.2.2
  have hWform : W = fun r => 6/c.gamma * (r*K r - V r) + V r*r^2*(F r)^2/2 -
      (r^2 * F r) * r * U r := by
    funext r
    unfold W QG.Canonical.Null.lowW QG.Canonical.Null.polarW QG.Canonical.Null.c₁
    change 2/c.gamma * ((2+1)*r*K r - 3*V r) + 2/4*V r*r^2*(F r)^2 -
      (r^2 * F r) * r * U r = _
    ring
  have hW : ContinuousAt W 0 := by
    rw [hWform]
    have hF := hF.continuousAt
    have hU := hU.continuousAt
    have hK := hK.continuousAt
    have hV := hV.continuousAt
    fun_prop
  have hW0 : W 0 = 0 := by
    rw [hWform]
    have hV0 : V 0 = 0 := (D.fields.vertex 0 D.zero_u).2.2.2.2
    simp [hV0]
  have hWD : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt W
      (r^2 * (F r * (K r * F r - U r) + r * (F r * deriv U r - U r * deriv F r))) r := by
    filter_upwards [hPos] with r hr
    have h := D.realize_lowPolar_derivative hχ hz hr
    change HasDerivAt W ((r^2 * F r) * deriv (fun s => s * U s) r -
      deriv (fun s => s^2 * F s) r * (r * U r) + r^2 * K r * (F r)^2) r at h
    have hNear : (0,r) ∈ P := ⟨D.zero_u,D.arc ⟨hr.1.le,hr.2⟩⟩
    have hFr := seedUpper_sliceR ((hf.contDiffAt (hP.mem_nhds hNear)).differentiableAt (by simp))
    have hUr := seedUpper_sliceR ((hu.contDiffAt (hP.mem_nhds hNear)).differentiableAt (by simp))
    change HasDerivAt F _ r at hFr
    change HasDerivAt U _ r at hUr
    have hC := ((hasDerivAt_id' r).fun_pow 2).fun_mul hFr.differentiableAt.hasDerivAt
    have hG := (hasDerivAt_id' r).fun_mul hUr.differentiableAt.hasDerivAt
    apply h.congr_deriv
    rw [hC.deriv,hG.deriv]
    ring
  have hLimit := faceLowPolar_tip_limit (hF.of_le (by simp)) (hU.of_le (by simp))
    (hK.of_le (by simp)) hVertex.1 hK0 hVertex.2.1 hW hW0 hWD
  obtain ⟨hF1,hU1,hU2,hF2⟩ := D.scalarVertexCoefficients hχ hz D.zero_u
  change deriv F 0 = _ at hF1
  change deriv U 0 = _ at hU1
  change deriv (deriv U) 0 = _ at hU2
  change deriv (deriv F) 0 = _ at hF2
  rw [hVertex.1,hVertex.2.2,hF1,hU1,hF2,hU2] at hLimit
  convert hLimit using 2
  ring

end QG.Scalar.Laboratory
