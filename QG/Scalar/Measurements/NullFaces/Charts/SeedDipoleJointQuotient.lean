import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointAmplitude
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDipoleRaw

/-! The jointly regular fifth-radius, second-amplitude dipole pivot on
the original signed seed charts. -/

noncomputable section
open Set Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private singletonPsi singletonConformal from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedUpper_sliceSmooth seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}

private theorem seedFibreDerivative_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} {I : Set ℝ} (hO : IsOpen O) (hI : IsOpen I)
    {f : X × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (O ×ˢ I))
    {p : X} (hp : p ∈ O) {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun s => f (p,s)) (seedFibreDerivative f (p,r)) r :=
  ((hf.contDiffAt ((hO.prod hI).mem_nhds ⟨hp,hr⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r p).prodMk (hasDerivAt_id' r))

private theorem seedDipoleCutLaw {χ : Test} {θ : Param} (hχ : Completion χ)
    {z : Label} {b τ : ℝ} (hz : Seed c χ θ z) (E : SeedDiamondRawInputs e z τ b)
    {r : ℝ} (hr : r ∈ Ioc 0 E.rim) :
    let D := E.realize hχ hz
    HasDerivAt (lowW D)
      (r^2 * (φr D r * (D.k (0,r) * φr D r - φu D r) +
        r * (φr D r * deriv (φu D) r - φu D r * deriv (φr D) r))) r := by
  intro D
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.2.2
  have hAt := (E.open_u.prod E.open_s).mem_nhds
    (show (0,r) ∈ E.U ×ˢ E.S from ⟨E.zero_u,E.arc ⟨hr.1.le,hr.2⟩⟩)
  have hR := seedUpper_sliceR ((hF.contDiffAt hAt).differentiableAt (by simp))
  have hT := seedUpper_sliceR ((hU.contDiffAt hAt).differentiableAt (by simp))
  change HasDerivAt (φr D) _ r at hR
  change HasDerivAt (φu D) _ r at hT
  have hC := ((hasDerivAt_id' r).fun_pow 2).fun_mul hR.differentiableAt.hasDerivAt
  have hG := (hasDerivAt_id' r).fun_mul hT.differentiableAt.hasDerivAt
  apply (E.realize_lowPolar_derivative hχ hz hr).congr_deriv
  change r^2 * φr D r * deriv (fun s => s * φu D s) r -
    deriv (fun s => s^2 * φr D s) r * (r * φu D r) +
    r^2 * D.k (0,r) * (φr D r)^2 = _
  rw [hC.deriv,hG.deriv]
  ring

theorem SeedDipoleJointContext.cutQuotient {χ : Test} {shape : ℝ}
    (C : SeedDipoleJointContext e χ shape) (hχ : Completion χ) :
    ∃ δ > 0, let O := ball (((0,shape) : Param),(0 : ℝ)) δ
      let I := Ioo (-δ) δ
      O ×ˢ I ⊆ C.chart.domain ∧
      ∃ F U Q : (Param × ℝ) × ℝ → ℝ,
      ContDiffOn ℝ ∞ F (O ×ˢ I) ∧ ContDiffOn ℝ ∞ U (O ×ˢ I) ∧
      ContDiffOn ℝ ∞ Q (O ×ˢ I) ∧
      (∀ a ∈ O ×ˢ I, C.radial a = a.1.1.1 * F a ∧ C.transverse a = a.1.1.1 * U a) ∧
      ∀ p ∈ O, p.1.1 ≠ 0 →
        ∀ {θ : Param} {b τ : ℝ} {z : Label} (hz : Seed c χ θ z) (E : SeedDiamondRawInputs e z τ b),
        let D := E.realize hχ hz
        (∀ r ∈ E.S, D.k (0,r) = C.mixed (p,r) ∧
          (0 ≤ r → φr D r = C.radial (p,r) ∧ φu D r = C.transverse (p,r))) →
        let J u := angularSliceDeriv E.fields.φ (u,0)
        (p.1.1^2 * Q (p,0) = -J 0 * deriv (deriv J) 0 / 15 +
          c.gamma * (J 0)^4 / 30 + 4 * (deriv J 0)^2 / 45) ∧
        (∀ r ∈ Ioc 0 D.rim, r ∈ I → lowW D r = r^5 * p.1.1^2 * Q (p,r)) := by
  obtain ⟨δ,hδ,hSub,F,U,hF,hU,hAmp⟩ := C.amplitudeFactor
  let O := ball (((0,shape) : Param),(0 : ℝ)) δ
  let I := Ioo (-δ) δ
  have hI₀ : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hK := C.smooth.1.mono hSub
  obtain ⟨Q,hQ,hTaylor⟩ :=
    seedDipoleJoint_quotient_of_reads isOpen_ball isOpen_Ioo (convex_Ioo _ _) hI₀ hK hF hU
  refine ⟨δ,hδ,hSub,F,U,Q,hF,hU,hQ,hAmp,?_⟩
  intro p hp hη θ b τ z hz E D hReads J
  let η := p.1.1
  have hS₀ := E.arc (show (0 : ℝ) ∈ Icc 0 E.rim from ⟨le_rfl,E.rim_pos.le⟩)
  have hK0 : C.mixed (p,0) = 1 :=
    (hReads 0 hS₀).1.symm.trans (E.fields.vertex 0 E.zero_u).2.2.2.1
  have hVertex := E.vertexScalarJet hχ hz E.zero_u
  have hk' : deriv (fun s => D.k (0,s)) 0 = 0 := hVertex.2.1
  have hKnear : (fun s => D.k (0,s)) =ᶠ[𝓝 0] fun s => C.mixed (p,s) := by
    filter_upwards [E.open_s.mem_nhds hS₀] with s hs
    exact (hReads s hs).1
  have hK1 : seedFibreDerivative C.mixed (p,0) = 0 := by
    rw [← (seedFibreDerivative_eq isOpen_ball isOpen_Ioo hK hp hI₀).deriv,← hKnear.deriv_eq,hk']
  have hOld0 : φr D 0 = φu D 0 := hVertex.1
  have hFU : F (p,0) = U (p,0) := by
    have h := (hReads 0 hS₀).2 le_rfl
    have hA := hAmp (p,0) ⟨hp,hI₀⟩
    rw [h.1,h.2,hA.1,hA.2] at hOld0
    exact mul_left_cancel₀ hη hOld0
  have hCut (r : ℝ) (hr : r ∈ Ioc 0 D.rim) (hrI : r ∈ I) :
      lowW D r = r^5 * η^2 * Q (p,r) := by
    have hFaceSub : Icc 0 r ⊆ E.S := (Icc_subset_Icc_right hr.2).trans E.arc
    have hI_sub : Icc 0 r ⊆ I := (convex_Ioo _ _).ordConnected.out hI₀ hrI
    have hW0 : lowW D 0 = 0 := by
      have hv0 : D.V (0,0) = 0 := (E.fields.vertex 0 E.zero_u).2.2.2.2
      simp [QG.Canonical.Null.lowW,QG.Canonical.Null.polarW,QG.Canonical.Null.c₁,hv0]
    have hWC : ContinuousOn (lowW D) (Icc 0 r) := by
      obtain ⟨hDφu,hDφr⟩ := seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.2.2
      have hline := (continuous_const (y := (0 : ℝ))).prodMk (continuous_id (X := ℝ))
      have hMaps : MapsTo (fun s => ((0 : ℝ),s)) (Icc 0 r) (E.U ×ˢ E.S) :=
        fun _ hs => ⟨E.zero_u,hFaceSub hs⟩
      have hD1 : ContinuousOn (φr D) (Icc 0 r) := hDφr.continuousOn.comp hline.continuousOn hMaps
      have hD2 : ContinuousOn (φu D) (Icc 0 r) := hDφu.continuousOn.comp hline.continuousOn hMaps
      have hKc : ContinuousOn (fun s => D.k (0,s)) (Icc 0 r) :=
        E.fields.smooth.1.continuousOn.comp hline.continuousOn hMaps
      have hVc : ContinuousOn (fun s => D.V (0,s)) (Icc 0 r) :=
        E.fields.smooth.2.1.continuousOn.comp hline.continuousOn hMaps
      unfold QG.Canonical.Null.lowW QG.Canonical.Null.polarW QG.Canonical.Null.c₁
      have hId : ContinuousOn (fun s : ℝ => s) (Icc 0 r) := continuous_id.continuousOn
      exact ((((hId.const_mul (2+1)).mul hKc).sub (hVc.const_mul 3)).const_mul
        (2/c.gamma) |>.add (((hVc.const_mul (2/4)).mul (hId.pow 2)).mul (hD1.pow 2))).sub
        ((((hId.pow 2).mul hD1).mul hId).mul hD2)
    refine hTaylor p hp hK0 hK1 hFU r hrI hr.1 η (lowW D) hW0 hWC ?_
    intro s hs
    have hsS := hFaceSub (Ioo_subset_Icc_self hs)
    have hsI := hI_sub (Ioo_subset_Icc_self hs)
    have hN : (E.S ∩ I ∩ Ioi 0) ∈ 𝓝 s :=
      ((E.open_s.inter isOpen_Ioo).inter isOpen_Ioi).mem_nhds ⟨⟨hsS,hsI⟩,hs.1⟩
    have hFn : φr D =ᶠ[𝓝 s] fun y => η * F (p,y) := by
      filter_upwards [hN] with y hy
      exact ((hReads y hy.1.1).2 (show 0 < y from hy.2).le).1.trans (hAmp (p,y) ⟨hp,hy.1.2⟩).1
    have hUn : φu D =ᶠ[𝓝 s] fun y => η * U (p,y) := by
      filter_upwards [hN] with y hy
      exact ((hReads y hy.1.1).2 (show 0 < y from hy.2).le).2.trans (hAmp (p,y) ⟨hp,hy.1.2⟩).2
    have hF' := hFn.deriv_eq.trans ((seedFibreDerivative_eq isOpen_ball isOpen_Ioo hF hp hsI).const_mul η).deriv
    have hU' := hUn.deriv_eq.trans ((seedFibreDerivative_eq isOpen_ball isOpen_Ioo hU hp hsI).const_mul η).deriv
    have h := seedDipoleCutLaw hχ hz E ⟨hs.1,hs.2.le.trans hr.2⟩
    change HasDerivAt (lowW D)
      (s^2 * (φr D s * (D.k (0,s) * φr D s - φu D s) +
        s * (φr D s * deriv (φu D) s - φu D s * deriv (φr D) s))) s at h
    rw [hFn.self_of_nhds,hUn.self_of_nhds,hF',hU',(hReads s hsS).1] at h
    exact h.congr_deriv (by ring)
  refine ⟨?_, hCut⟩
  have hLine : Continuous (fun r : ℝ => (p,r)) := continuous_const.prodMk continuous_id
  have hQA : ContinuousAt (fun r => Q (p,r)) 0 :=
    (hQ.continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hp,hI₀⟩)).comp hLine.continuousAt
  have hLim : Tendsto (fun r => η^2 * Q (p,r)) (𝓝[>] (0 : ℝ)) (𝓝 (η^2 * Q (p,0))) :=
    (continuousAt_const.mul hQA).tendsto.mono_left nhdsWithin_le_nhds
  have hNearRim : {r : ℝ | r ≤ D.rim} ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds E.rim_pos
  have hEq : (fun r => η^2 * Q (p,r)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r => lowW D r / r^5 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds hNearRim, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hI₀)] with r hr hrR hrI
    apply (eq_div_iff (pow_ne_zero 5 (ne_of_gt (show 0 < r from hr)))).2
    rw [hCut r ⟨hr,hrR⟩ hrI]
    ring
  exact tendsto_nhds_unique_of_eventuallyEq hLim (E.realize_dipole_tip_limit hχ hz) hEq

end QG.Scalar.Laboratory
