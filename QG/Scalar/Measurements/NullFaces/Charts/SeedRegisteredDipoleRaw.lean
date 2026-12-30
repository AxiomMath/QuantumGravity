import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointTube
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointScalar
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMargins
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointReads
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimRegularSlab
import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments

/-! The registered seed chart with its shared signed ADM-time graph. -/

noncomputable section
open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open PilotGrazingAmbient PilotGrazingNewtonMargin NativePilotAdmission
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private singletonPsi singletonConformal singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

open private polarCertified_of_raw from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMargins

open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Retain the joint incoming radius and areal parameter when mounting the
original registered singleton on the common regular slab. -/
theorem seedRegistered_jointRawDipoleInputs {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ k₀ > (0 : ℝ), ∃ ε > 0, ∃ W : Set (Param × ℝ), IsOpen W ∧ ((0,shape),0) ∈ W ∧
      ∃ R σ : (Param × ℝ) × ℝ → ℝ,
        let Wpos := W ∩ {w | 0 < w.1.1}
        ContinuousOn R (W ×ˢ Ioo (-ε) ε) ∧ ContinuousOn σ (W ×ˢ Ioo (-ε) ε) ∧
        ContDiffOn ℝ ∞ R (Wpos ×ˢ Ioo (-ε) ε) ∧ ContDiffOn ℝ ∞ σ (Wpos ×ˢ Ioo (-ε) ε) ∧
        ∃ C : SeedDipoleJointContext e χ shape,
        ∀ w ∈ W, 0 < w.2 →
          (rimStrengthToAmplitude c w.1,w.2) ∈ C.args ∧
          ∃ D : SeedDiamondRawInputs e (seedLabel c χ w.1) τ w.2,
            (∀ r ∈ Icc 0 D.rim, k₀ ≤ D.fields.k (0,r)) ∧
            FacePolarCertified (D.realize hχ (seedLabel_spec c χ w.1)) ∧
            (∀ r ∈ D.S,
              let p := rimStrengthToAmplitude c w.1
              let a := ((p,C.chart.tip (p,w.2)),r)
              a ∈ C.chart.domain ∧ D.fields.k (0,r) = C.mixed a ∧
              (0 ≤ r →
                φr (D.realize hχ (seedLabel_spec c χ w.1)) r = C.radial a ∧
                φu (D.realize hχ (seedLabel_spec c χ w.1)) r = C.transverse a)) ∧
            (let p := rimStrengthToAmplitude c w.1
             ∃ T : ℝ → ℝ, ContDiffOn ℝ ∞ T D.U ∧ T 0 = C.chart.tip (p,w.2) ∧
               ∀ u ∈ D.U, D.q (u,0) = (T u,0) ∧
                 HasDerivAt T (-(seedIncoming_signedLapse e χ (p,T u,0))⁻¹) u ∧
                 D.fields.φ (u,0) = seedIncoming_signedScalar e χ (p,T u,0)) ∧
            R (w,0) = w.2 ∧ σ (w,0) = D.rim ∧
            ∀ t ∈ Ioo (-ε) ε, σ (w,t) ∈ D.S ∧ D.q (0,σ (w,t)) = (t,R (w,t)) ∧
              HasDerivAt (fun u => R (w,u))
                (-(seedUpper_speed (singletonPsi e (seedLabel c χ w.1))
                  (singletonLapse e (seedLabel c χ w.1))
                  (singletonShift e (seedLabel c χ w.1)) (t,R (w,t)))) t := by
  let J := Ioo (-τ) τ
  let ψ := seedIncoming_signedPsi e χ
  let α := seedIncoming_signedLapse e χ
  let β := seedIncoming_signedShift e χ
  obtain ⟨O,hO,hOrigin,hψ,hα,hβ,hψPos,hαPos,hβZero⟩ :=
    seedIncoming_registeredProfiles e G hFlow hLift χ shape
  obtain ⟨Oscalar,hOscalar,hScalar₀,hScalar⟩ := seedIncoming_signedScalar_near e G hFlow χ shape
  let O' := (O ∩ (fun a : Param × ℝ × ℝ => a.2.1) ⁻¹' J) ∩ Oscalar
  have hO' : IsOpen O' := (hO.inter (isOpen_Ioo.preimage continuous_snd.fst)).inter hOscalar
  have hOrigin' : ((0,shape),0,0) ∈ O' := ⟨⟨hOrigin,neg_lt_zero.mpr hτ,hτ⟩,hScalar₀⟩
  obtain ⟨k₀,hk₀,ε,hε,S,hS,hConv,R₀,σ₀,hR₀,hσ₀,Q,hTube⟩ :=
    seedIncoming_jointRawPolarTube hO' hOrigin' ψ α β
    (hψ.mono (inter_subset_left.trans inter_subset_left))
    (hα.mono (inter_subset_left.trans inter_subset_left))
    (hβ.mono (inter_subset_left.trans inter_subset_left))
    c.gamma (seedIncoming_signedScalar e χ) (hScalar.mono inter_subset_right)
    (fun _ ha => hψPos _ ha.1.1) (fun _ ha => hαPos _ ha.1.1) hβZero
  let reparam (w : Param × ℝ) := (rimStrengthToAmplitude c w.1,w.2)
  have hReparam : Continuous reparam := by
    unfold reparam rimStrengthToAmplitude
    fun_prop
  have hReparam0 : reparam ((0,shape),0) = ((0,shape),0) := by
    simp [reparam,rimStrengthToAmplitude]
  have hReg := (continuous_fst.continuousAt :
    ContinuousAt (Prod.fst : Param × ℝ → Param) ((0,shape),0)).tendsto.eventually
    (rimSeed_eventually_regularSlab e χ shape hτ)
  obtain ⟨d,hd,hSmall⟩ := Metric.eventually_nhds_iff.mp hReg
  let W : Set (Param × ℝ) := reparam ⁻¹' ball ((0,shape),0) ε ∩ ball ((0,shape),0) d
  have hW : IsOpen W := (isOpen_ball.preimage hReparam).inter isOpen_ball
  have hW₀ : ((0,shape),0) ∈ W :=
    ⟨by change reparam ((0,shape),0) ∈ ball ((0,shape),0) ε
        rw [hReparam0]
        exact mem_ball_self hε,mem_ball_self hd⟩
  let arg (a : (Param × ℝ) × ℝ) := (reparam a.1,a.2)
  let R (a : (Param × ℝ) × ℝ) := R₀ (arg a)
  let σ (a : (Param × ℝ) × ℝ) := σ₀ (arg a)
  let Wpos := W ∩ {w : Param × ℝ | 0 < w.1.1}
  have hArg : Continuous arg := (hReparam.comp continuous_fst).prodMk continuous_snd
  have hA : ContDiffOn ℝ ∞ arg (Wpos ×ˢ Ioo (-ε) ε) := by
    have hSqrt : ContDiffOn ℝ ∞ (fun a : (Param × ℝ) × ℝ =>
        Real.sqrt (a.1.1.1 / (Real.pi * c.G))) (Wpos ×ˢ Ioo (-ε) ε) :=
      (contDiffOn_fst.fst.fst.div_const _).sqrt fun a ha =>
        (div_pos ha.1.2 (mul_pos Real.pi_pos c.gravity)).ne'
    exact ((hSqrt.prodMk contDiffOn_fst.fst.snd).prodMk contDiffOn_fst.snd).prodMk
      contDiffOn_snd
  let C : SeedDipoleJointContext e χ shape :=
    ⟨ball ((0,shape),0) ε,isOpen_ball,mem_ball_self hε,O',Q,
      hψ.mono (inter_subset_left.trans inter_subset_left),
      hα.mono (inter_subset_left.trans inter_subset_left),
      hβ.mono (inter_subset_left.trans inter_subset_left),
      hScalar.mono inter_subset_right,
      fun _ ha => hψPos _ ha.1.1,fun _ ha => hαPos _ ha.1.1⟩
  refine ⟨k₀,hk₀,ε,hε,W,hW,hW₀,R,σ,
    hR₀.continuousOn.comp hArg.continuousOn (fun a ha => ⟨ha.1.1,ha.2⟩),
    hσ₀.continuousOn.comp hArg.continuousOn (fun a ha => ⟨ha.1.1,ha.2⟩),
    hR₀.comp hA (fun a ha => ⟨ha.1.1.1,ha.2⟩),
    hσ₀.comp hA (fun a ha => ⟨ha.1.1.1,ha.2⟩),C,?_⟩
  intro w hw hb
  refine ⟨hw.1,?_⟩
  have hwTube := hTube (reparam w) hw.1
  have hwReg := hSmall (mem_ball.mp hw.2)
  let z := seedLabel c χ w.1
  let Ψ := singletonPsi e z
  let N := singletonLapse e z
  let V := singletonShift e z
  let g := QG.Canonical.waitMetric e [(z,0)] 0
  let f := QG.Canonical.waitScalar e [(z,0)] 0
  let fAxis (a : QuotientPoint) := f (a.1,radialPoint a.2)
  have hRegJ : ∀ t ∈ J, QG.Canonical.Regular e [(z,t)] :=
    fun t ht => hwReg t (Ioo_subset_Icc_self ht)
  obtain ⟨hΨ,hN,hV,hFAxis,hG,hF,hPos,hSpher,hCentre,hField⟩ :=
    seedRaw_regularFields (e := e) hχ (seedLabel_spec c χ w.1) hRegJ
  have hPsiEq (a : QuotientPoint) : ψ ((reparam w).1,a.1,a.2) = Ψ a := by
    rcases a with ⟨t,r⟩
    unfold ψ Ψ reparam z seedIncoming_signedPsi seedIncoming_signedConformal
      singletonPsi singletonConformal
    rw [seedIncoming_signedAux_strength]
  have hAlphaEq (a : QuotientPoint) : α ((reparam w).1,a.1,a.2) = N a := by
    rcases a with ⟨t,r⟩
    unfold α N reparam z seedIncoming_signedLapse singletonLapse
    rw [seedIncoming_signedAux_strength]
  have hBetaEq (a : QuotientPoint) : β ((reparam w).1,a.1,a.2) = V a := by
    rcases a with ⟨t,r⟩
    unfold β V reparam z seedIncoming_signedShift singletonShift
    rw [seedIncoming_signedAux_strength]
  obtain ⟨tip,htip,rim,hrim,hArealRim,hArc,U,hU,hU₀,T,q,
    hTSmooth,hT₀,hAxis,hq,hInj,hEquator,hChart,hLower,hRadius₀,hParameter₀,hTipDate,hQ,hDom,hGraph⟩ := hwTube hb
  have hZero : (0 : ℝ) ∈ S := hArc ⟨le_rfl,hrim.le⟩
  have hTip : q (0,0) = (tip,0) := hT₀ ▸ (hAxis 0 hU₀).1
  have hDates (a : QuotientPoint) (ha : a ∈ U ×ˢ S) : (q a).1 ∈ J :=
    (hChart a ha).1.1.2
  have hTipMem : tip ∈ Ioo 0 τ := by
    have h := hDates (0,0) ⟨hU₀,hZero⟩
    rw [hTip] at h
    exact ⟨htip,h.2⟩
  let v := seedUpper_speed Ψ N V
  have hRayData (a : QuotientPoint) (ha : a ∈ U ×ˢ S) :
      0 < v (q a) ∧ Ψ (q a)^2 * (q a).2 = a.2 ∧ (0 < a.2 → 0 < (q a).2) ∧
        ∃ d > 0, HasDerivAt (fun r => q (a.1,r)) (-d,v (q a)*d) a.2 := by
    have h := (hChart a ha).2
    simpa only [v,seedUpper_speed,hPsiEq (q a),hAlphaEq (q a),hBetaEq (q a)] using h
  let A := J ×ˢ (univ : Set Space3)
  let Oaxis := J ×ˢ (univ : Set ℝ)
  have hA : IsOpen A := isOpen_Ioo.prod isOpen_univ
  have hOaxis : IsOpen Oaxis := isOpen_Ioo.prod isOpen_univ
  have hG₂ : ContDiffOn ℝ 2 g A :=
    contDiffOn_metric_of_entries hA (fun i j => (hG i j).of_le (by simp))
  have hClock (u : ℝ) (hu : u ∈ U) : HasDerivAt T (-(N (T u,0))⁻¹) u := by
    simpa only [hAlphaEq (T u,0)] using (hAxis u hu).2.2
  obtain ⟨F,hk⟩ := seedUpper_bondiFields_eq (c := c) (g := g) (f := f)
    hU hS hConv hZero hq
    hOaxis (fun a ha => ⟨hDates a ha,mem_univ _⟩)
    (ψ := Ψ) (α := N) (β := V) (fAxis := fAxis) hΨ hN hV hFAxis
    (fun a ha => (hPos a ha).1) (fun a ha => (hPos a ha).2)
    (fun a ha => (hRayData a ha).2.1) (fun a ha => (hRayData a ha).2.2.1)
    (fun a ha => (hRayData a ha).1) (fun a ha => (hRayData a ha).2.2.2)
    (fun u hu => (hAxis u hu).1) hClock (fun t ht => hCentre t ht.1)
    hA hG₂ (fun a ha => (hField a ha).1)
    (fun a ha => (hF.contDiffAt (hA.mem_nhds ha)).differentiableAt (by simp))
    (fun a ha => (hField a ha).2)
    (fun a ha hr' n hn => ⟨⟨ha.1,mem_univ _⟩,hSpher a ha hr' n hn⟩)
  let D : SeedDiamondRawInputs e z τ w.2 := {
    future := tip
    rim := rim
    U := U
    S := S
    q := q
    future_mem := hTipMem
    radius_pos := hb
    rim_pos := hrim
    areal_rim := ?_
    regular := hRegJ
    centre := ?_
    open_u := hU
    zero_u := hU₀
    open_s := hS
    convex_s := hConv
    arc := hArc
    smooth := hq
    injective := hInj
    date := hDates
    tip := hTip
    equator := hEquator
    ray := fun a ha => ⟨(hRayData a ha).1,(hRayData a ha).2.2.2⟩
    fields := F }
  · have hScalarEq (t s : ℝ) :
        seedIncoming_signedScalar e χ ((reparam w).1,t,s) = fAxis (t,s) :=
      seedIncoming_signedScalar_strength e χ w.1 t s
    have hControls (r : ℝ) (hr : r ∈ Icc 0 rim) :
        k₀ ≤ F.k (0,r) ∧ |F.k (0,r) - 1| ≤ 1/8 ∧
          SeedPolarScalarSmall c.gamma
            (r * deriv (fun s => fAxis (q (0,s))) r)
            (r * deriv (fun s => fAxis (q (s,r))) 0) := by
      have hUnit : F.k (0,0) = 1 := (F.vertex 0 hU₀).2.2.2.1
      have h := hLower r hr
      rw [funext hPsiEq,funext hAlphaEq,funext hBetaEq,← hk,hUnit] at h
      simpa only [hScalarEq] using h
    have hActual (r : ℝ) (hr : r ∈ Icc 0 rim) :
        SeedPolarScalarSmall c.gamma
          (r * φr (D.realize hχ (seedLabel_spec c χ w.1)) r)
          (r * φu (D.realize hχ (seedLabel_spec c χ w.1)) r) := by
      rcases hr.1.eq_or_lt with h | h
      · subst r
        norm_num [SeedPolarScalarSmall]
      let P := U ×ˢ (S ∩ Ioi (0 : ℝ))
      have hP : IsOpen P := hU.prod (hS.inter isOpen_Ioi)
      have hAt : ((0,r) : QuotientPoint) ∈ P := ⟨hU₀,hArc hr,h⟩
      have hEq : F.φ =ᶠ[𝓝 ((0,r) : QuotientPoint)] (fAxis ∘ q) := by
        filter_upwards [hP.mem_nhds hAt] with a ha
        have h := (F.metric a ⟨ha.1,ha.2.1⟩ ha.2.2 (axis 0) (by simp [axis])).1
        exact h.symm
      have hR := (hEq.comp_tendsto (show Tendsto (fun s : ℝ => ((0 : ℝ),s)) (𝓝 r)
        (𝓝 ((0,r) : QuotientPoint)) from (continuous_const.prodMk continuous_id).continuousAt)).deriv_eq
      have hU' := (hEq.comp_tendsto (show Tendsto (fun s : ℝ => (s,r)) (𝓝 (0 : ℝ))
        (𝓝 ((0,r) : QuotientPoint)) from (continuous_id.prodMk continuous_const).continuousAt)).deriv_eq
      change SeedPolarScalarSmall c.gamma (r * deriv (fun s => F.φ (0,s)) r)
        (r * deriv (fun s => F.φ (s,r)) 0)
      simp only [Function.comp_def] at hR hU'
      rw [hR,hU']
      exact (hControls r hr).2.2
    have hPolar := D.polarMargins hχ (seedLabel_spec c χ w.1)
      (fun r hr => (hControls r hr).2.1) hActual
    obtain ⟨v,hv,hFactor,hVZero,hMargins⟩ := hPolar
    refine ⟨D,?_,polarCertified_of_raw hv hFactor hVZero hMargins,?_,?_,hRadius₀,hParameter₀,?_⟩
    · exact fun r hr => (hControls r hr).1
    · let p := (reparam w).1
      let a (r : ℝ) := ((p,tip),r)
      let A := D.realize hχ (seedLabel_spec c χ w.1)
      have hClock₀ : HasDerivAt T (-(α (p,tip,0))⁻¹) 0 := by
        rw [← hT₀]
        exact (hAxis 0 hU₀).2.2
      have hReadArmor (r : ℝ) (hr : r ∈ S) : a r ∈ C.chart.domain := hDom r hr
      have hJointEq : fAxis ∘ q = fun a => jointScalarPullback (seedIncoming_signedScalar e χ)
          C.chart.chart ((p,T a.1),a.2) := by
        funext a
        change fAxis (q a) = seedIncoming_signedScalar e χ (p,
          (C.chart.chart ((p,T a.1),a.2)).1,(C.chart.chart ((p,T a.1),a.2)).2)
        rw [hScalarEq]
        exact congrArg fAxis (congrFun hQ a)
      have hReadPos (r : ℝ) (hr : r ∈ S) (hr₀ : 0 < r) :
          φr A r = C.radial (a r) ∧ φu A r = C.transverse (a r) := by
        let P := U ×ˢ (S ∩ Ioi (0 : ℝ))
        have hP : IsOpen P := hU.prod (hS.inter isOpen_Ioi)
        have hAt : ((0,r) : QuotientPoint) ∈ P := ⟨hU₀,hr,hr₀⟩
        have hEq : F.φ =ᶠ[𝓝 ((0,r) : QuotientPoint)] fAxis ∘ q := by
          filter_upwards [hP.mem_nhds hAt] with a ha
          exact (F.metric a ⟨ha.1,ha.2.1⟩ ha.2.2 (axis 0) (by simp [axis])).1.symm
        rw [hJointEq] at hEq
        have hR := (hEq.comp_tendsto (show Tendsto (fun s : ℝ => ((0 : ℝ),s)) (𝓝 r)
          (𝓝 ((0,r) : QuotientPoint)) from (continuous_const.prodMk continuous_id).continuousAt)).deriv_eq
        have hU' := (hEq.comp_tendsto (show Tendsto (fun s : ℝ => (s,r)) (𝓝 (0 : ℝ))
          (𝓝 ((0,r) : QuotientPoint)) from (continuous_id.prodMk continuous_const).continuousAt)).deriv_eq
        have hJoint := jointScalarPullback_smooth C.chart.chart_smooth C.scalar_smooth C.chart.states
        have hExact := seedJointScalarReads_eq hClock₀ hT₀
          ((hJoint.contDiffAt (C.chart.open_domain.mem_nhds (hReadArmor r hr))).differentiableAt (by simp))
        exact ⟨hR.trans hExact.1,hU'.trans hExact.2⟩
      have hReadZero : φr A 0 = C.radial (a 0) ∧ φu A 0 = C.transverse (a 0) := by
        obtain ⟨hG,hF⟩ := seedUpper_sliceSmooth (hU.prod hS) F.smooth.2.2
        have hAt : ((0,0) : QuotientPoint) ∈ U ×ˢ S := ⟨hU₀,hZero⟩
        have hLine : ContDiff ℝ ∞ (fun r : ℝ => ((0 : ℝ),r)) := contDiff_const.prodMk contDiff_id
        have hR : ContinuousAt (φr A) 0 :=
          ((hF.contDiffAt ((hU.prod hS).mem_nhds hAt)).comp 0 hLine.contDiffAt).continuousAt
        have hU' : ContinuousAt (φu A) 0 :=
          ((hG.contDiffAt ((hU.prod hS).mem_nhds hAt)).comp 0 hLine.contDiffAt).continuousAt
        have hP : Continuous a := continuous_const.prodMk continuous_id
        have hJointAt := C.chart.open_domain.mem_nhds (hReadArmor 0 hZero)
        have hJR : ContinuousAt (C.radial ∘ a) 0 :=
          (C.smooth.2.1.continuousOn.continuousAt hJointAt).comp hP.continuousAt
        have hJU : ContinuousAt (C.transverse ∘ a) 0 :=
          (C.smooth.2.2.continuousOn.continuousAt hJointAt).comp hP.continuousAt
        have hEq : ∀ᶠ s in 𝓝[>] (0 : ℝ), φr A s = C.radial (a s) ∧ φu A s = C.transverse (a s) := by
          have hSN : S ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (hS.mem_nhds hZero)
          filter_upwards [hSN, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs hs₀
          exact hReadPos s hs hs₀
        exact ⟨tendsto_nhds_unique_of_eventuallyEq (hR.tendsto.mono_left nhdsWithin_le_nhds)
          (hJR.tendsto.mono_left nhdsWithin_le_nhds) (hEq.mono fun _ hs => hs.1),
          tendsto_nhds_unique_of_eventuallyEq (hU'.tendsto.mono_left nhdsWithin_le_nhds)
          (hJU.tendsto.mono_left nhdsWithin_le_nhds) (hEq.mono fun _ hs => hs.2)⟩
      intro r hr
      have hOut : a r ∈ C.chart.domain ∧ F.k (0,r) = C.mixed (a r) ∧
          (0 ≤ r → φr A r = C.radial (a r) ∧ φu A r = C.transverse (a r)) := by
        refine ⟨hReadArmor r hr,?_,?_⟩
        · rw [hk,← funext hPsiEq,← funext hAlphaEq,← funext hBetaEq,hQ]
          exact seedJointAffineCoefficient_eq hClock₀ hT₀
            ((C.chart.chart_smooth.contDiffAt (C.chart.open_domain.mem_nhds
              (hReadArmor r hr))).differentiableAt (by simp))
        · intro hr₀
          rcases hr₀.eq_or_lt with he | hp
          · subst r
            exact hReadZero
          · exact hReadPos r hr hp
      simpa only [a,hTipDate] using hOut
    · refine ⟨T,hTSmooth,hT₀.trans hTipDate,?_⟩
      intro u hu
      have hAxisEq := (hAxis u hu).1
      refine ⟨hAxisEq,(hAxis u hu).2.2,?_⟩
      have hAt : (u,(0 : ℝ)) ∈ U ×ˢ S := ⟨hu,hZero⟩
      have hLine : Continuous (fun r : ℝ => (u,r)) := continuous_const.prodMk continuous_id
      have hProf : ContDiffOn ℝ ∞ (fAxis ∘ q) (U ×ˢ S) :=
        hFAxis.comp hq (fun a ha => ⟨hDates a ha, mem_univ _⟩)
      have hRead : ContinuousAt (fun r => F.φ (u,r)) 0 :=
        ((F.smooth.2.2.contDiffAt ((hU.prod hS).mem_nhds hAt)).continuousAt).comp
          hLine.continuousAt
      have hOrig : ContinuousAt (fun r => fAxis (q (u,r))) 0 :=
        ((hProf.contDiffAt ((hU.prod hS).mem_nhds hAt)).continuousAt).comp hLine.continuousAt
      have hEq : (fun r => F.φ (u,r)) =ᶠ[𝓝[>] (0 : ℝ)] fun r => fAxis (q (u,r)) := by
        filter_upwards [nhdsWithin_le_nhds (hS.mem_nhds hZero),
          self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr hr₀
        exact (F.metric (u,r) ⟨hu,hr⟩ hr₀ (axis 0) (by simp [axis])).1.symm
      have hCentral := tendsto_nhds_unique_of_eventuallyEq
        (hRead.tendsto.mono_left nhdsWithin_le_nhds)
        (hOrig.tendsto.mono_left nhdsWithin_le_nhds) hEq
      change F.φ (u,0) = fAxis (q (u,0)) at hCentral
      rw [hAxisEq,← hScalarEq] at hCentral
      exact hCentral
    · intro t ht
      obtain ⟨hParameter,hExact,hDeriv⟩ := hGraph t ht
      refine ⟨hParameter,hExact,?_⟩
      simpa only [R,arg,seedUpper_speed,hPsiEq (t,R (w,t)),hAlphaEq (t,R (w,t)),
        hBetaEq (t,R (w,t))] using hDeriv

  · change rim = ψ ((reparam w).1,0,w.2)^2 * w.2 at hArealRim
    rw [hPsiEq (0,w.2)] at hArealRim
    exact hArealRim
  · intro t ht
    rw [(hCentre t ht).2]
    exact neg_lt_zero.mpr (sq_pos_of_pos (hPos (t,0) ⟨ht,mem_univ _⟩).2)


end QG.Scalar.Laboratory
