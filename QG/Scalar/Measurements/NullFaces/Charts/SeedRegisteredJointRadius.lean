import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingJointTube
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimRegularSlab
import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments

/-! The registered seed chart with its shared signed ADM-time graph. -/

noncomputable section
open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open PilotGrazingAmbient PilotGrazingNewtonMargin NativePilotAdmission
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private singletonPsi singletonConformal singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Retain the joint incoming radius and areal parameter when mounting the
original registered singleton on the common regular slab. -/
theorem seedRegistered_jointRawInputs {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ k₀ > (0 : ℝ), ∃ ε > 0, ∃ W : Set (Param × ℝ), IsOpen W ∧ ((0,shape),0) ∈ W ∧
      ∃ R σ : (Param × ℝ) × ℝ → ℝ,
        let Wpos := W ∩ {w | 0 < w.1.1}
        ContinuousOn R (W ×ˢ Ioo (-ε) ε) ∧ ContinuousOn σ (W ×ˢ Ioo (-ε) ε) ∧
        ContDiffOn ℝ ∞ R (Wpos ×ˢ Ioo (-ε) ε) ∧ ContDiffOn ℝ ∞ σ (Wpos ×ˢ Ioo (-ε) ε) ∧
        ∀ w ∈ W, 0 < w.2 →
          ∃ D : SeedDiamondRawInputs e (seedLabel c χ w.1) τ w.2,
            (∀ r ∈ Icc 0 D.rim, k₀ ≤ D.fields.k (0,r)) ∧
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
  let O' := O ∩ (fun a : Param × ℝ × ℝ => a.2.1) ⁻¹' J
  have hO' : IsOpen O' := hO.inter (isOpen_Ioo.preimage continuous_snd.fst)
  have hOrigin' : ((0,shape),0,0) ∈ O' := ⟨hOrigin,neg_lt_zero.mpr hτ,hτ⟩
  obtain ⟨k₀,hk₀,ε,hε,S,hS,hConv,R₀,σ₀,hR₀,hσ₀,hTube⟩ :=
    seedIncoming_jointRawTube hO' hOrigin' ψ α β
    (hψ.mono inter_subset_left) (hα.mono inter_subset_left) (hβ.mono inter_subset_left)
    (fun _ ha => hψPos _ ha.1) (fun _ ha => hαPos _ ha.1) hβZero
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
  refine ⟨k₀,hk₀,ε,hε,W,hW,hW₀,R,σ,
    hR₀.continuousOn.comp hArg.continuousOn (fun a ha => ⟨ha.1.1,ha.2⟩),
    hσ₀.continuousOn.comp hArg.continuousOn (fun a ha => ⟨ha.1.1,ha.2⟩),
    hR₀.comp hA (fun a ha => ⟨ha.1.1.1,ha.2⟩),
    hσ₀.comp hA (fun a ha => ⟨ha.1.1.1,ha.2⟩),?_⟩
  intro w hw hb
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
    _,hT₀,hAxis,hq,hInj,hEquator,hChart,hLower,hRadius₀,hParameter₀,hGraph⟩ := hwTube hb
  have hZero : (0 : ℝ) ∈ S := hArc ⟨le_rfl,hrim.le⟩
  have hTip : q (0,0) = (tip,0) := hT₀ ▸ (hAxis 0 hU₀).1
  have hDates (a : QuotientPoint) (ha : a ∈ U ×ˢ S) : (q a).1 ∈ J :=
    (hChart a ha).1.2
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
  · refine ⟨D,?_,hRadius₀,hParameter₀,?_⟩
    · intro r hr
      change k₀ ≤ F.k (0,r)
      rw [hk]
      rw [← funext hPsiEq,← funext hAlphaEq,← funext hBetaEq]
      exact hLower r hr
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


/-- Integrate the mixed coefficient on the literal realized affine clock. -/
theorem SeedDiamondRawInputs.realize_affine_lower {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b k₀ : ℝ} {χ : Test} {p : Param}
    (D : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ p z)
    (hK : ∀ r ∈ Icc 0 D.rim, k₀ ≤ D.fields.k (0,r)) :
    k₀ * D.rim ≤ (D.realize hχ hz).B := by
  have hC : ContinuousOn (fun r => D.fields.k (0,r)) (Icc 0 D.rim) :=
    D.fields.smooth.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨D.zero_u,D.arc hr⟩)
  have hI := intervalIntegral.integral_mono_on (μ := volume) D.rim_pos.le (intervalIntegrable_const (c := k₀))
    (hC.intervalIntegrable_of_Icc D.rim_pos.le) hK
  change k₀ * D.rim ≤ ∫ s in 0..D.rim, D.fields.k (0,s)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hI

end QG.Scalar.Laboratory
