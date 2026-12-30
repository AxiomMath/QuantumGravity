import QG.Scalar.Measurements.NullFaces.Charts.SeedArealScalarWave

/-! Central jets of the original signed Bondi fields, read from the
two characteristic background equations. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The central scalar partials agree. The original mixed Bondi
coefficient has zero first derivative and the stated second derivative. -/
theorem SeedDiamondRawInputs.vertexScalarJet {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {u : ℝ} (hu : u ∈ D.U) :
    let p := angularSliceDeriv D.fields.φ (u,0)
    let k s := D.fields.k (u,s)
    radialSliceDeriv D.fields.φ (u,0) = p ∧
      deriv k 0 = 0 ∧ deriv (deriv k) 0 = c.gamma / 4 * p^2 := by
  let P := D.U ×ˢ D.S
  let F := radialSliceDeriv D.fields.φ
  let U := angularSliceDeriv D.fields.φ
  let k s := D.fields.k (u,s)
  let V s := D.fields.V (u,s)
  let f s := F (u,s)
  let w s := U (u,s)
  have hP : IsOpen P := D.open_u.prod D.open_s
  have hZero : (0 : ℝ) ∈ D.S := D.arc ⟨le_rfl,D.rim_pos.le⟩
  have hAt : (u,0) ∈ P := ⟨hu,hZero⟩
  have hNear := hP.mem_nhds hAt
  have hLine : ContDiff ℝ ∞ (fun s : ℝ => (u,s)) := contDiff_const.prodMk contDiff_id
  have hPositive : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ (u,r) ∈ P := by
    have h := hLine.continuous.continuousAt.tendsto.eventually (hP.mem_nhds hAt)
    exact (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      (h.filter_mono nhdsWithin_le_nhds)
  obtain ⟨hKzero,hVzero⟩ := (D.fields.vertex u hu).2.2.2
  have hK₀ : k 0 = 1 := hKzero
  have hV₀ : V 0 = 0 := hVzero
  have hK : ContDiffAt ℝ ∞ k 0 := (D.fields.smooth.1.contDiffAt hNear).comp 0 hLine.contDiffAt
  have hV : ContDiffAt ℝ ∞ V 0 := (D.fields.smooth.2.1.contDiffAt hNear).comp 0 hLine.contDiffAt
  have hKd := hK.derivWithin (m := 1) (by simp)
  have hVd := hV.derivWithin (m := 1) (by simp)
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hP D.fields.smooth.2.2
  have hF₁ := (seedUpper_sliceSmooth hP hF).2
  have hU₁ := (seedUpper_sliceSmooth hP hU).2
  have hf : ContDiffAt ℝ ∞ f 0 := (hF.contDiffAt hNear).comp 0 hLine.contDiffAt
  have hw : ContDiffAt ℝ ∞ w 0 := (hU.contDiffAt hNear).comp 0 hLine.contDiffAt
  let q r := c.gamma / 4 * r * k r * (f r)^2
  have hKLaw : deriv k =ᶠ[𝓝[>] (0 : ℝ)] q := by
    filter_upwards [hPositive] with r hr
    exact (D.radialConstraint hχ hz hr.2 hr.1).deriv
  have hVLaw : deriv V =ᶠ[𝓝[>] (0 : ℝ)] k := by
    filter_upwards [hPositive] with r hr
    exact (D.fields.radialEinstein (u,r) hr.2 hr.1).deriv
  have hVd₀ : deriv V 0 = 1 := by
    have hL := hVd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hR := hK.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact (tendsto_nhds_unique hL (hR.congr' hVLaw.symm)).trans hK₀
  have hRatio : Tendsto (fun r => V r/r) (𝓝[>] 0) (𝓝 1) := by
    have h := (hV.differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero_right
    simpa only [zero_add,hV₀,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm,hVd₀] using h
  have hSame : f 0 = w 0 := by
    have hId : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hFl := hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hUl := hw.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hKl := hK.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hVl := hV.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hFl₁ := (hF₁.continuousOn.continuousAt hNear).tendsto.comp
      (hLine.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    have hUl₁ := (hU₁.continuousOn.continuousAt hNear).tendsto.comp
      (hLine.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    have hL := (hUl.add (hId.mul hUl₁)).const_mul (2 : ℝ)
    have hR := ((hKl.mul hFl).add (hVl.mul hFl₁)).add (hRatio.mul hFl)
    have hEq : (fun r => 2 * (w r + r * radialSliceDeriv U (u,r))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r => k r * f r + V r * radialSliceDeriv F (u,r) + V r/r * f r) := by
      filter_upwards [hPositive] with r hr
      have h := D.scalarWave hχ hz hr.2 hr.1
      change 2 * (w r + r * radialSliceDeriv U (u,r)) =
        k r * f r + V r * (radialSliceDeriv F (u,r) + f r/r) at h
      calc
        _ = _ := h
        _ = _ := by ring
    have h := tendsto_nhds_unique hL (hR.congr' hEq.symm)
    rw [hK₀,hV₀] at h
    linarith only [h]
  have hq₀ : q 0 = 0 := by simp [q]
  have hq : HasDerivAt q (c.gamma / 4 * (f 0)^2) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (c.gamma / 4)).fun_mul
      (hK.differentiableAt (by simp)).hasDerivAt).fun_mul ((hf.differentiableAt (by simp)).hasDerivAt.pow 2)
    simpa [q,hK₀] using h
  have hK₁ : deriv k 0 = 0 :=
    (tendsto_nhds_unique
      (hKd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hKLaw.symm)).trans hq₀
  have hK₂ : deriv (deriv k) 0 = c.gamma / 4 * (f 0)^2 := by
    have hL := (hKd.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero_right
    have hR := hq.tendsto_slope_zero_right
    have hL' : Tendsto (fun r : ℝ => r⁻¹ • deriv k r) (𝓝[>] 0)
        (𝓝 (deriv (deriv k) 0)) := by
      simpa only [zero_add,hK₁,sub_zero] using hL
    have hR' : Tendsto (fun r : ℝ => r⁻¹ • q r) (𝓝[>] 0)
        (𝓝 (c.gamma / 4 * (f 0)^2)) := by
      refine hR.congr' (Eventually.of_forall fun r => ?_)
      rw [zero_add,hq₀,sub_zero]
    exact tendsto_nhds_unique hL'
      (hR'.congr' (hKLaw.mono fun r hr => congrArg (fun y : ℝ => r⁻¹ • y) hr.symm))
  change f 0 = w 0 ∧ deriv k 0 = 0 ∧ deriv (deriv k) 0 = c.gamma / 4 * (w 0)^2
  exact ⟨hSame,hK₁,hK₂.trans (congrArg (fun a : ℝ => c.gamma / 4 * a^2) hSame)⟩

end QG.Scalar.Laboratory
