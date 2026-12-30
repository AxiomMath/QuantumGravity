import QG.Scalar.Measurements.NullFaces.Charts.SeedArealScalarWave
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The temporal Einstein identity from radial conservation in the original signed chart. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem seedSlice_mixed {f : ℝ × ℝ → ℝ} {a : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f a) :
    radialSliceDeriv (angularSliceDeriv f) a = angularSliceDeriv (radialSliceDeriv f) a := by
  have hF := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hNear := (hf.eventually (by norm_num)).mono fun _ hs => hs.differentiableAt (by norm_num)
  have hU : angularSliceDeriv f =ᶠ[𝓝 a] fun p => fderiv ℝ f p (1,0) :=
    hNear.mono fun _ hs => angularSliceDeriv_eq hs
  have hR : radialSliceDeriv f =ᶠ[𝓝 a] fun p => fderiv ℝ f p (0,1) :=
    hNear.mono fun _ hs => radialSliceDeriv_eq hs
  have hUd := (hF.clm_apply (differentiableAt_const ((1,0) : ℝ × ℝ))).congr_of_eventuallyEq hU
  have hRd := (hF.clm_apply (differentiableAt_const ((0,1) : ℝ × ℝ))).congr_of_eventuallyEq hR
  rw [radialSliceDeriv_eq hUd,angularSliceDeriv_eq hRd,hU.fderiv_eq,hR.fderiv_eq]
  rw [fderiv_clm_apply hF (differentiableAt_const ((1,0) : ℝ × ℝ)),
    fderiv_clm_apply hF (differentiableAt_const ((0,1) : ℝ × ℝ))]
  simpa using (hf.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedAreal_temporalJets (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ × ℝ}
    (ha : a ∈ E.U ×ˢ E.S) (hr : 0 < a.2) :
    let K := E.fields.k
    let V := E.fields.V
    let F := radialSliceDeriv E.fields.φ
    let logK p := Real.log (K p)
    HasDerivAt (fun s => angularSliceDeriv V (a.1,s)) (angularSliceDeriv K a) a.2 ∧
    HasDerivAt (fun s => angularSliceDeriv logK (a.1,s))
      (c.gamma/2 * a.2 * F a * radialSliceDeriv (angularSliceDeriv E.fields.φ) a) a.2 := by
  intro K V F logK
  let P := E.U ×ˢ E.S
  have hP : IsOpen P := E.open_u.prod E.open_s
  have hNear := hP.mem_nhds ha
  have hK : ContDiffOn ℝ ∞ K P := E.fields.smooth.1
  have hV : ContDiffOn ℝ ∞ V P := E.fields.smooth.2.1
  have hφ : ContDiffOn ℝ ∞ E.fields.φ P := E.fields.smooth.2.2
  have hLog : ContDiffOn ℝ ∞ logK P := hK.log fun p hp => (E.fields.k_pos p hp).ne'
  have hLog' := seedUpper_sliceSmooth hP hLog
  have hV' := seedUpper_sliceSmooth hP hV
  have hF : ContDiffOn ℝ ∞ F P := (seedUpper_sliceSmooth hP hφ).2
  have hLine : ContinuousAt (fun t : ℝ => (t,a.2)) a.1 := continuousAt_id.prodMk continuousAt_const
  have hU : ∀ᶠ t in 𝓝 a.1, (t,a.2) ∈ P := hLine.tendsto.eventually hNear
  constructor
  · have h := seedUpper_sliceR ((hV'.1.contDiffAt hNear).differentiableAt (by simp))
    refine h.congr_deriv ((seedSlice_mixed ((hV.contDiffAt hNear).of_le (by simp))).trans ?_)
    have hEq : (fun t => radialSliceDeriv V (t,a.2)) =ᶠ[𝓝 a.1] fun t => K (t,a.2) :=
      hU.mono fun t ht => (E.fields.radialEinstein (t,a.2) ht hr).deriv
    exact hEq.deriv_eq
  · have h := seedUpper_sliceR ((hLog'.1.contDiffAt hNear).differentiableAt (by simp))
    refine h.congr_deriv ((seedSlice_mixed ((hLog.contDiffAt hNear).of_le (by simp))).trans ?_)
    have hEq : (fun t => radialSliceDeriv logK (t,a.2)) =ᶠ[𝓝 a.1]
        fun t => c.gamma/4 * a.2 * (F (t,a.2))^2 := by
      filter_upwards [hU] with t ht
      have hKl := E.radialConstraint hχ hz ht hr
      have hk : K (t,a.2) ≠ 0 := (E.fields.k_pos (t,a.2) ht).ne'
      have h := (hKl.log hk).deriv
      change radialSliceDeriv logK (t,a.2) =
        c.gamma/4 * a.2 * K (t,a.2) * (F (t,a.2))^2 / K (t,a.2) at h
      rw [h]
      field_simp [hk]
    have hFu := seedUpper_sliceU ((hF.contDiffAt hNear).differentiableAt (by simp))
    have hDiff := ((hFu.fun_pow 2).const_mul (c.gamma/4 * a.2)).deriv
    have hMixed := seedSlice_mixed ((hφ.contDiffAt hNear).of_le (by simp))
    change deriv (fun t => radialSliceDeriv logK (t,a.2)) a.1 = _
    rw [hEq.deriv_eq,hDiff,← hMixed]
    ring

/-- On every positive cut in the original signed incoming seed chart,
`V_u − (k_u/k)V = (γ/2)g(g − Vφ_r)` for `g = rφ_u`. The integration
constant is fixed by the actual signed vertex. -/
theorem SeedDiamondRawInputs.temporalConstraint (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ × ℝ}
    (ha : a ∈ E.U ×ˢ E.S) (hr : 0 < a.2) :
    let K := E.fields.k
    let V := E.fields.V
    let F := radialSliceDeriv E.fields.φ
    let G := a.2 * angularSliceDeriv E.fields.φ a
    angularSliceDeriv V a - (angularSliceDeriv K a / K a) * V a =
      c.gamma/2 * G * (G - V a * F a) := by
  rcases a with ⟨u,r⟩
  intro K V F G
  let P := E.U ×ˢ E.S
  let logK p := Real.log (K p)
  let U := angularSliceDeriv E.fields.φ
  let S := angularSliceDeriv logK
  let g s := s * U (u,s)
  let Q s := angularSliceDeriv V (u,s) - S (u,s) * V (u,s) -
    c.gamma/2 * (g s * (g s - V (u,s) * F (u,s)))
  have hP : IsOpen P := E.open_u.prod E.open_s
  have hK : ContDiffOn ℝ ∞ K P := E.fields.smooth.1
  have hV : ContDiffOn ℝ ∞ V P := E.fields.smooth.2.1
  have hLog : ContDiffOn ℝ ∞ logK P := hK.log fun p hp => (E.fields.k_pos p hp).ne'
  have hS := (seedUpper_sliceSmooth hP hLog).1
  have hVu := (seedUpper_sliceSmooth hP hV).1
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hP E.fields.smooth.2.2
  have h0 : (0 : ℝ) ∈ E.S := E.arc ⟨le_rfl,E.rim_pos.le⟩
  have hArc : Icc 0 r ⊆ E.S := E.convex_s.ordConnected.out h0 ha.2
  have hLine (s : ℝ) : ContDiffAt ℝ ∞ (fun t : ℝ => (u,t)) s := contDiffAt_const.prodMk contDiffAt_id
  have hQC (s : ℝ) (hs : s ∈ Icc 0 r) : ContinuousAt Q s := by
    have hn := hP.mem_nhds (show (u,s) ∈ P from ⟨ha.1,hArc hs⟩)
    have hVc := (hV.contDiffAt hn).comp s (hLine s)
    have hFc := (hF.contDiffAt hn).comp s (hLine s)
    have hgc : ContDiffAt ℝ ∞ g s := contDiffAt_id.mul ((hU.contDiffAt hn).comp s (hLine s))
    exact ((((hVu.contDiffAt hn).comp s (hLine s)).sub
      (((hS.contDiffAt hn).comp s (hLine s)).mul hVc)).sub
      (contDiffAt_const.mul (hgc.mul (hgc.sub (hVc.mul hFc)))) : ContDiffAt ℝ ∞ Q s).continuousAt
  have hAngK (s : ℝ) (hs : s ∈ E.S) : S (u,s) = angularSliceDeriv K (u,s) / K (u,s) := by
    have hn := hP.mem_nhds (show (u,s) ∈ P from ⟨ha.1,hs⟩)
    exact ((seedUpper_sliceU ((hK.contDiffAt hn).differentiableAt (by simp))).log
      (E.fields.k_pos (u,s) ⟨ha.1,hs⟩).ne').deriv
  have hQ₀ : Q 0 = 0 := by
    have hVert : V (u,0) = 0 := (E.fields.vertex u ha.1).2.2.2.2
    have hVzero : (fun t => V (t,0)) =ᶠ[𝓝 u] 0 := by
      filter_upwards [E.open_u.mem_nhds ha.1] with t ht
      exact (E.fields.vertex t ht).2.2.2.2
    have hVu₀ : angularSliceDeriv V (u,0) = 0 := by
      change deriv (fun t => V (t,0)) u = 0
      simpa using hVzero.deriv_eq
    simp [Q,g,hVert,hVu₀]
  have hQ' (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt Q 0 s := by
    have hsS := hArc (Ioo_subset_Icc_self hs)
    have hsP : (u,s) ∈ P := ⟨ha.1,hsS⟩
    have hn := hP.mem_nhds hsP
    obtain ⟨hVu',hS'⟩ := seedAreal_temporalJets E hχ hz hsP hs.1
    have hV' := E.fields.radialEinstein (u,s) hsP hs.1
    have hU' := seedUpper_sliceR ((hU.contDiffAt hn).differentiableAt (by simp))
    have hF' := seedUpper_sliceR ((hF.contDiffAt hn).differentiableAt (by simp))
    have hg' : HasDerivAt g (U (u,s) + s * radialSliceDeriv U (u,s)) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).fun_mul hU'
    have hWave := E.scalarWave hχ hz hsP hs.1
    change 2 * (U (u,s) + s * radialSliceDeriv U (u,s)) =
      K (u,s) * F (u,s) + V (u,s) * (radialSliceDeriv F (u,s) + F (u,s)/s) at hWave
    apply ((hVu'.sub (hS'.mul hV')).sub
      ((hg'.mul (hg'.sub (hV'.mul hF'))).const_mul (c.gamma/2))).congr_deriv
    change angularSliceDeriv K (u,s) -
        (c.gamma/2 * s * F (u,s) * radialSliceDeriv U (u,s) * V (u,s) + S (u,s) * K (u,s)) -
      c.gamma/2 * ((U (u,s) + s * radialSliceDeriv U (u,s)) * (g s - V (u,s) * F (u,s)) +
        g s * ((U (u,s) + s * radialSliceDeriv U (u,s)) -
          (K (u,s) * F (u,s) + V (u,s) * radialSliceDeriv F (u,s)))) = 0
    have hk : K (u,s) ≠ 0 := (E.fields.k_pos (u,s) hsP).ne'
    rw [hAngK s hsS, div_mul_cancel₀ _ hk]
    dsimp only [g]
    field_simp [hs.1.ne'] at hWave
    linear_combination -(c.gamma/2 * U (u,s)) * hWave
  obtain ⟨s,hs,hSlope⟩ := exists_deriv_eq_slope (f := Q) hr
    (fun s hs => (hQC s hs).continuousWithinAt) (fun s hs => (hQ' s hs).differentiableAt.differentiableWithinAt)
  rw [(hQ' s hs).deriv,hQ₀,sub_zero,sub_zero] at hSlope
  have hQr : Q r = 0 := (div_eq_zero_iff.mp hSlope.symm).resolve_right hr.ne'
  have h := sub_eq_zero.mp hQr
  change angularSliceDeriv V (u,r) - S (u,r) * V (u,r) = c.gamma/2 * (g r * (g r - V (u,r) * F (u,r))) at h
  rw [hAngK r ha.2] at h
  simpa only [mul_assoc] using h

end QG.Scalar.Laboratory
