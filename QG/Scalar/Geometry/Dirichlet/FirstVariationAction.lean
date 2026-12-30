import QG.Scalar.Geometry.Dirichlet.FirstVariationFinite
import QG.Scalar.Geometry.Dirichlet.FirstVariationIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Differentiability and the actual first variation of the zero-source action
on compact variation planes, before imposing stationarity. -/

noncomputable section
open Filter Matrix Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

private def parameterInjection : (ℝ × ℝ) →L[ℝ] ParamPlane :=
  (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0

private def parameterD (c : Constants) (p : ParamPlane) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ (paramPlaneDensity c) p).comp parameterInjection

private def parameterDD (c : Constants) (p : ParamPlane) :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (fderiv ℝ (parameterD c) p).comp parameterInjection

private theorem parameterD_smooth (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    ContDiffAt ℝ 1 (parameterD c) p :=
  ((paramPlaneDensity_smooth c p hp (n := 2)).fderiv_right (m := 1) (by norm_num)).clm_comp
    contDiffAt_const

private theorem parameterDD_continuousAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    ContinuousAt (parameterDD c) p := by
  have h := (parameterD_smooth c hp).fderiv_right (m := 0) (by norm_num)
  exact h.continuousAt.clm_comp continuousAt_const

private theorem parameterInjection_hasFDerivAt (p : ℝ × ℝ) (X : PlaneInputs) :
    HasFDerivAt (fun q => ((q,X) : ParamPlane)) parameterInjection p :=
  (hasFDerivAt_id p).prodMk (hasFDerivAt_const X p)

private theorem paramPlaneDensity_hasFDerivAt (c : Constants) (p : ℝ × ℝ) (X : PlaneInputs)
    (hp : 0 < paramPlaneDet (p,X)) :
    HasFDerivAt (fun q => paramPlaneDensity c (q,X)) (parameterD c (p,X)) p := by
  have hf := (paramPlaneDensity_smooth c (p,X) hp (n := 1)).differentiableAt_one.hasFDerivAt
  exact hf.comp p (parameterInjection_hasFDerivAt p X)

private theorem parameterD_hasFDerivAt (c : Constants) (p : ℝ × ℝ) (X : PlaneInputs)
    (hp : 0 < paramPlaneDet (p,X)) :
    HasFDerivAt (fun q => parameterD c (q,X)) (parameterDD c (p,X)) p := by
  have hf := (parameterD_smooth c hp).differentiableAt_one.hasFDerivAt
  exact hf.comp p (parameterInjection_hasFDerivAt p X)

private theorem compactPlane_action_calculus {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    let K := auxiliarySupport v ∪ auxiliarySupport w
    let B := planeInputs c y a v w
    let A := fun p : ℝ × ℝ => Energy.action c y 0 (a + p.1 • v + p.2 • w)
    HasFDerivAt A (∫ x in K, parameterD c (0,B x)) 0 ∧
      ContDiffAt ℝ 2 A 0 ∧ Integrable (fun x => parameterD c (0,B x)) (volume.restrict K) := by
  intro K B A
  have hK : IsCompact K := (auxiliarySupport_compact hv).union (auxiliarySupport_compact hw)
  have hB : Continuous B := planeInputs_continuous hr hy ha hv hw
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ x, 0 < paramPlaneDet (p,B x) := by
    filter_upwards [Energy.plane_margins hr hv hw] with p hp x
    change 0 < (((baseDensityValues c y a x).shiftBy (valuesOfJet (planeJet v w (p,x))) 1).metric).det
    rw [densityPlane_metric (c := c) (y := y) (a := a) (v := v) (w := w) (p,x)]
    exact (hp x).1.det_pos
  have h₀ (x : Space3) : 0 < paramPlaneDet (0,B x) := hpos.self_of_nhds x
  obtain ⟨r,hr',hball⟩ := Metric.mem_nhds_iff.mp hpos
  let U := Metric.closedBall (0 : ℝ × ℝ) (r/2)
  have hU : IsCompact U := isCompact_closedBall _ _
  have hU0 : (0 : ℝ × ℝ) ∈ interior U :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (half_pos hr'))
  have hUp (p : ℝ × ℝ) (hp : p ∈ U) (x : Space3) : 0 < paramPlaneDet (p,B x) :=
    hball ((Metric.mem_closedBall.mp hp).trans_lt (half_lt_self hr')) x
  let F (p : ℝ × ℝ) (x : Space3) := paramPlaneDensity c (p,B x) - paramPlaneDensity c (0,B x)
  let D (p : ℝ × ℝ) (x : Space3) := parameterD c (p,B x)
  let DD (p : ℝ × ℝ) (x : Space3) := parameterDD c (p,B x)
  have hproj : Continuous (fun p : TestPlane => ((p.1,B p.2) : ParamPlane)) :=
    continuous_fst.prodMk (hB.comp continuous_snd)
  have hproj₀ : Continuous (fun p : TestPlane => ((0,B p.2) : ParamPlane)) :=
    continuous_const.prodMk (hB.comp continuous_snd)
  have hF : ContinuousOn (fun p : TestPlane => F p.1 p.2) (U ×ˢ K) := by
    intro p hp
    have hp₁ := (paramPlaneDensity_smooth c (p.1,B p.2) (hUp _ hp.1 _) (n := 0)).continuousAt
    have hp₀ := (paramPlaneDensity_smooth c (0,B p.2) (h₀ p.2) (n := 0)).continuousAt
    exact ((hp₁.comp_of_eq (hproj.continuousAt (x := p)) rfl).sub
      (hp₀.comp_of_eq (hproj₀.continuousAt (x := p)) rfl)).continuousWithinAt
  have hD : ContinuousOn (fun p : TestPlane => D p.1 p.2) (U ×ˢ K) := by
    intro p hp
    have hd := (parameterD_smooth c (hUp p.1 hp.1 p.2)).continuousAt
    exact (hd.comp_of_eq (hproj.continuousAt (x := p)) rfl).continuousWithinAt
  have hDD : ContinuousOn (fun p : TestPlane => DD p.1 p.2) (U ×ˢ K) := by
    intro p hp
    exact ((parameterDD_continuousAt c (hUp p.1 hp.1 p.2)).comp_of_eq
      (hproj.continuousAt (x := p)) rfl).continuousWithinAt
  have hFD (x : Space3) (_ : x ∈ K) (p : ℝ × ℝ) (hp : p ∈ U) :
      HasFDerivAt (fun q => F q x) (D p x) p :=
    (paramPlaneDensity_hasFDerivAt c p (B x) (hUp _ hp _)).sub_const _
  have hD'D (x : Space3) (_ : x ∈ K) (p : ℝ × ℝ) (hp : p ∈ U) :
      HasFDerivAt (fun q => D q x) (DD p x) p :=
    parameterD_hasFDerivAt c p (B x) (hUp _ hp _)
  have hrep (p : ℝ × ℝ) (x : Space3) :
      firstAuxDensity c y (a + p.1 • v + p.2 • w) x = paramPlaneDensity c (p,B x) :=
    firstAuxDensity_eq_densityAtJet c (Energy.data y) a v w x p.1 p.2
      (fun f hf => ((ha f hf).differentiable (by norm_num) x))
      (fun f hf => ((hv f hf).2 1).differentiable one_ne_zero x)
      (fun f hf => ((hw f hf).2 1).differentiable one_ne_zero x)
      (fun i j => (hr.metric i j).differentiable (by norm_num) x)
  have he : A =ᶠ[𝓝 0] (fun p => (∫ x in K, F p x) + Energy.action c y 0 a) := by
    filter_upwards [compact_zeroSource_plane_difference_of_contDiff_two hr hy ha hf hv hw] with p hp
    have hb := hrep 0
    simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero] at hb
    change Energy.action c y 0 (a + p.1 • v + p.2 • w) = _
    simpa only [F, hrep, hb] using (sub_eq_iff_eq_add.mp hp)
  have hDer := compactParam_integral_hasFDerivAt hU hK hU0 hF hD hFD
  have hC2 := compactParam_integral_contDiffAt_two hU hK hU0 hF hD hDD hFD hD'D
  exact ⟨(hDer.add_const _).congr_of_eventuallyEq he, (hC2.add contDiffAt_const).congr_of_eventuallyEq he,
    compactParam_integrable hK hD (interior_subset hU0)⟩

/-- The zero-source plane field in `Energy.Stationary` follows from local
regularity, the base finiteness and smoothness of the input fields. -/
theorem zeroSource_planes_of_contDiff_two {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    let plane := fun p : ℝ × ℝ => a + p.1 • v + p.2 • w
    (∀ᶠ p in 𝓝 0, Energy.finite c y 0 (plane p)) ∧
      ContDiffAt ℝ 2 (Energy.action c y 0 ∘ plane) 0 :=
  ⟨finite_zeroSource_plane_of_contDiff_two hr hy ha hf hv hw, (compactPlane_action_calculus hr hy ha hf hv hw).2.1⟩

private theorem parameterD_eval_first (c : Constants) (X : PlaneInputs)
    (hp : 0 < paramPlaneDet (0,X)) :
    parameterD c (0,X) (1,0) =
      fderiv ℝ (densityAtJet c (DensityValues.ofCoords X.1) (DensityRates.ofCoords X.2.1)) 0 X.2.2.1 := by
  have hparam : HasDerivAt (fun t : ℝ => ((t,0) : ℝ × ℝ)) (1,0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
  have hActual := (paramPlaneDensity_hasFDerivAt c 0 X hp).comp_hasDerivAt_of_eq 0 hparam rfl
  have hJet := densityAtJet_smooth c (DensityValues.ofCoords X.1) (DensityRates.ofCoords X.2.1) 0
    (n := 1) (by simpa only [paramPlaneDet,paramPlaneJet,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero] using hp)
  have hline : HasDerivAt (fun t : ℝ => t • X.2.2.1) X.2.2.1 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const X.2.2.1
  have hJetDeriv := hJet.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp only [zero_smul])
  have he : (fun t : ℝ => paramPlaneDensity c (((t,0) : ℝ × ℝ),X)) =
      fun t => densityAtJet c (DensityValues.ofCoords X.1) (DensityRates.ofCoords X.2.1) (t • X.2.2.1) := by
    funext t
    simp only [paramPlaneDensity, paramPlaneJet, zero_smul, add_zero]
  change HasDerivAt (fun t : ℝ => paramPlaneDensity c ((t,0),X)) _ 0 at hActual
  rw [he] at hActual
  exact hActual.unique hJetDeriv

private theorem jetAt_zero_outside {v : Aux} {x : Space3} (hx : x ∉ auxiliarySupport v) :
    auxiliaryJetAt v x = 0 := by
  have h (i : AuxiliarySlot) : auxiliarySlot v i =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hx (mem_iUnion.mpr ⟨i,h⟩)
  funext i
  rcases i with i | ⟨i,k⟩
  · exact (h i).eq_of_nhds
  · change partialD (auxiliarySlot v i) k x = 0
    rw [partialD, (h i).fderiv_eq (𝕜 := ℝ)]
    exact congrFun (partialD_zero k) x

/-- The actual canonical first variation on compact smooth tests, prior to
the imposition of any critical equation. -/
theorem zeroSource_action_firstVariation_of_contDiff_two {c : Constants} {y : Amp} {a v : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) :
    HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v))
      (∫ x, fderiv ℝ (densityAtJet c (baseDensityValues c y a x) (baseDensityRates c y a x)) 0
        (auxiliaryJetAt v x)) 0 := by
  let K := auxiliarySupport v ∪ auxiliarySupport 0
  have hK : IsCompact K := (auxiliarySupport_compact hv).union
    (auxiliarySupport_compact compactVariation_zero)
  let B := planeInputs c y a v 0
  obtain ⟨hDer,_,hInt⟩ := compactPlane_action_calculus hr hy ha hf hv compactVariation_zero
  have hline : HasDerivAt (fun t : ℝ => ((t,0) : ℝ × ℝ)) (1,0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
  have h := hDer.comp_hasDerivAt_of_eq 0 hline rfl
  change HasDerivAt _ ((∫ x in K, parameterD c (0,B x)) (1,0)) 0 at h
  rw [ContinuousLinearMap.integral_apply hInt] at h
  have hcoeff (x : Space3) :
      parameterD c (0,B x) (1,0) =
        fderiv ℝ (densityAtJet c (baseDensityValues c y a x) (baseDensityRates c y a x)) 0
          (auxiliaryJetAt v x) := by
    have hp : 0 < paramPlaneDet (0,B x) := by
      change 0 < (((baseDensityValues c y a x).shiftBy
        (valuesOfJet (planeJet v 0 ((0 : ℝ × ℝ),x))) 1).metric).det
      rw [densityPlane_metric (c := c) (y := y) (a := a) (v := v) (w := 0) ((0 : ℝ × ℝ),x)]
      simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
      change 0 < ((Energy.data y).metric c (Energy.potentials a) x).det
      exact (hr.positive x).det_pos
    exact parameterD_eval_first c (B x) hp
  have he : (∫ x in K, parameterD c (0,B x) (1,0)) =
      ∫ x, fderiv ℝ (densityAtJet c (baseDensityValues c y a x) (baseDensityRates c y a x)) 0
        (auxiliaryJetAt v x) := by
    simp only [hcoeff]
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, jetAt_zero_outside (fun e => hx (Or.inl e)), map_zero]
  rw [he] at h
  simpa only [Function.comp_def, zero_smul, add_zero] using h

theorem zeroSource_planes_of_regular {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    let plane := fun p : ℝ × ℝ => a + p.1 • v + p.2 • w
    (∀ᶠ p in 𝓝 0, Energy.finite c y 0 (plane p)) ∧
      ContDiffAt ℝ 2 (Energy.action c y 0 ∘ plane) 0 :=
  zeroSource_planes_of_contDiff_two hr hy (fun f hf => ha f hf 2) hf hv hw

theorem zeroSource_action_firstVariation {c : Constants} {y : Amp} {a v : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hf : Energy.finite c y 0 a) (hv : QG.ScalarModel.variation v) :
    HasDerivAt (fun t : ℝ => Energy.action c y 0 (a + t • v))
      (∫ x, fderiv ℝ (densityAtJet c (baseDensityValues c y a x) (baseDensityRates c y a x)) 0
        (auxiliaryJetAt v x)) 0 :=
  zeroSource_action_firstVariation_of_contDiff_two hr hy (fun f hf => ha f hf 2) hf hv

end QG.Scalar.Geometry
