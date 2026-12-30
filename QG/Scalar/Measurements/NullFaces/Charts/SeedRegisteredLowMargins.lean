import QG.Scalar.Measurements.NullFaces.Charts.SeedCentralJointLimit
import QG.Scalar.Measurements.NullFaces.Charts.SeedCentralDipoleJets
import QG.Scalar.Measurements.NullFaces.Charts.SeedLowCutSelection
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointQuotient

/-! Uniform high and low harmonic pivots on one family of actual
registered diamonds. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private singletonPsi singletonConformal from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}

/-- Fix the reference profile shape and choose the radial cap before
restricting the positive parameter neighbourhood. Both polar estimates
on each selected face use its original scalar and the same signed chart. -/
theorem seedRegistered_rawPolarLow (e : QG.Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) {shape τ : ℝ} (hShape : 0 < shape) (hτ : 0 < τ) :
    ∃ d > (0 : ℝ), SeedRegisteredRawFamily e hχ shape τ
      (fun θ {_} {_} D =>
        let η := (rimStrengthToAmplitude c θ).1
        FacePolarCertified D ∧ (0 < θ.1 → FaceLowPolarBound D (min (|η| * d) (η^2 * d)))) := by
  obtain ⟨k₀,hk₀,ε,hε,W,hW,hW₀,R,σ,hRC,hσC,hR,hσ,C,hRaw⟩ :=
    seedRegistered_jointRawDipoleInputs e G hFlow hLift hχ shape hτ
  obtain ⟨δ,hδ,_,F,U,Q,hF,hU,hQ,hAmp,hCut⟩ := C.cutQuotient hχ
  let w₀ : Param × ℝ := ((0,shape),0)
  let O := ball w₀ δ
  let I := Ioo (-δ) δ
  have hO₀ : w₀ ∈ O := mem_ball_self hδ
  have hI₀ : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hNear := (isOpen_ball.prod isOpen_Ioo).mem_nhds (show (w₀,0) ∈ O ×ˢ I from ⟨hO₀,hI₀⟩)
  have hFC := hF.continuousOn.continuousAt hNear
  have hUC := hU.continuousOn.continuousAt hNear
  have hQC := hQ.continuousOn.continuousAt hNear
  let reparam (w : Param × ℝ) := (rimStrengthToAmplitude c w.1,w.2)
  let axis (w : Param × ℝ) := ((reparam w).1,C.chart.tip (reparam w))
  have hReparam : Continuous reparam := by unfold reparam rimStrengthToAmplitude; fun_prop
  have hReparam₀ : reparam w₀ = w₀ := by simp [reparam,w₀,rimStrengthToAmplitude]
  have hAxis₀ : axis w₀ = w₀ := by
    simp only [axis,hReparam₀,w₀,C.chart.tip_zero]
  have hTipC : ContinuousAt C.chart.tip w₀ :=
    C.chart.tip_smooth.continuousOn.continuousAt (C.open_args.mem_nhds C.args_reference)
  have hAxisC : ContinuousAt axis w₀ := by
    have hTip : ContinuousAt C.chart.tip (reparam w₀) := by rwa [hReparam₀]
    exact (continuous_fst.continuousAt.comp hReparam.continuousAt).prodMk
      (hTip.comp hReparam.continuousAt)
  let path (s : ℝ) : Param × ℝ := ((s,shape),s)
  have hPath : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
    have hC : Continuous path := (continuous_id.prodMk continuous_const).prodMk continuous_id
    exact hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hAxisT : Tendsto (fun s => axis (path s)) (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
    rw [← hAxis₀]
    exact hAxisC.tendsto.comp hPath
  have hPathW := hPath.eventually (hW.mem_nhds hW₀)
  have hAxisO := hAxisT.eventually (isOpen_ball.mem_nhds hO₀)
  let axisPair (w : Param × ℝ) : ℝ × ℝ := ((axis w).1.1,(axis w).2)
  have hPairT : Tendsto (fun s => axisPair (path s))
      (𝓝[>] (0 : ℝ)) (𝓝[{a : ℝ × ℝ | 0 < a.1}] (0,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_fst.fst.prodMk continuous_snd).continuousAt.tendsto.comp hAxisT, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact Real.sqrt_pos.2 (div_pos hs (mul_pos Real.pi_pos c.gravity))
  let Sφ (a : ℝ × ℝ) := seedIncoming_signedScalar e χ ((a.1,shape),a.2,0)
  let v (a : ℝ × ℝ) := -(seedIncoming_signedLapse e χ ((a.1,shape),a.2,0))⁻¹
  let j (n : ℕ) (a : ℝ × ℝ) := centralProperJet v Sφ n a / a.1
  let coeff (a : ℝ × ℝ) := -j 1 a * j 3 a / 15 + c.gamma * a.1^2 * (j 1 a)^4 / 30 +
    4 * (j 2 a)^2 / 45
  obtain ⟨hs₁,hs₂,hs₃⟩ := seedIncoming_centralProperJet_jointLimits e G hFlow hLift hχ shape
  have hη : Tendsto (fun a : ℝ × ℝ => a.1)
      (𝓝[{a : ℝ × ℝ | 0 < a.1}] (0,0)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hCoeff : Tendsto coeff (𝓝[{a : ℝ × ℝ | 0 < a.1}] (0,0)) (𝓝 (2*shape/5)) := by
    have h := ((hs₁.neg.mul hs₃).div tendsto_const_nhds (by norm_num : (15 : ℝ) ≠ 0)).add
        (((tendsto_const_nhds (x := c.gamma)).mul (hη.pow 2)).mul (hs₁.pow 4)
          |>.div tendsto_const_nhds (by norm_num : (30 : ℝ) ≠ 0))
        |>.add (((tendsto_const_nhds (x := (4 : ℝ))).mul (hs₂.pow 2)).div
          tendsto_const_nhds (by norm_num : (45 : ℝ) ≠ 0))
    convert h using 2
    ring
  obtain ⟨K,hK,hK₀,hSφ,hv⟩ := seedIncoming_centralProperJet_regular e G hFlow hLift χ shape
  have hPathK : ∀ᶠ s in 𝓝[>] (0 : ℝ), axisPair (path s) ∈ K :=
    (hPairT.mono_right nhdsWithin_le_nhds).eventually (hK.mem_nhds hK₀)
  have hTrace : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      F (axis (path s),0) = j 1 (axisPair (path s)) ∧
      U (axis (path s),0) = j 1 (axisPair (path s)) ∧
      Q (axis (path s),0) = coeff (axisPair (path s)) := by
    filter_upwards [self_mem_nhdsWithin,hPathW,hAxisO,hPathK] with s (hs : 0 < s) hsW hsO hsK
    let w := path s
    let p := (reparam w).1
    let η := p.1
    have hη' : 0 < η := Real.sqrt_pos.2 (div_pos hs (mul_pos Real.pi_pos c.gravity))
    obtain ⟨_,E,_,_,hReads,hClock,_,_,_⟩ := hRaw w hsW hs
    obtain ⟨T,hT,hT₀,hRead⟩ := hClock
    have hClockNear := E.open_u.mem_nhds E.zero_u
    have hDate : ContinuousAt (fun u => (η,T u)) 0 :=
      continuousAt_const.prodMk (hT.continuousOn.continuousAt hClockNear)
    have hKnear : ∀ᶠ u in 𝓝 (0 : ℝ), (η,T u) ∈ K := by
      apply hDate.tendsto.eventually
      rw [hT₀]
      exact hK.mem_nhds hsK
    have hJ := seedCentralDipoleJets
      (hKnear.mono fun _ hu => hSφ.contDiffAt (hK.mem_nhds hu))
      (hKnear.mono fun _ hu => hv.contDiffAt (hK.mem_nhds hu))
      (show ∀ᶠ u in 𝓝 0, HasDerivAt T (v (η,T u)) u from
        (show ∀ᶠ u in 𝓝 0, u ∈ E.U from hClockNear).mono fun _ hu => (hRead _ hu).2.1)
      (show (fun u => E.fields.φ (u,0)) =ᶠ[𝓝 0] fun u => Sφ (η,T u) from
        (show ∀ᶠ u in 𝓝 0, u ∈ E.U from hClockNear).mono fun _ hu => (hRead _ hu).2.2)
    let hz := seedLabel_spec c χ w.1
    let D := E.realize hχ hz
    have hR (r : ℝ) (hr : r ∈ E.S) :
        D.k (0,r) = C.mixed (axis w,r) ∧
          (0 ≤ r → φr D r = C.radial (axis w,r) ∧ φu D r = C.transverse (axis w,r)) :=
      (hReads r hr).2
    have hS₀ := E.arc (show (0 : ℝ) ∈ Icc 0 E.rim from ⟨le_rfl,E.rim_pos.le⟩)
    obtain ⟨hRf,hUf⟩ := (hR 0 hS₀).2 le_rfl
    have hAmp₀ := hAmp (axis w,0) ⟨hsO,hI₀⟩
    have hSame : φr D 0 = φu D 0 := (E.vertexScalarJet hχ hz E.zero_u).1
    have hU0 : φu D 0 = centralProperJet v Sφ 1 (axisPair w) := by
      change angularSliceDeriv E.fields.φ (0,0) = _
      exact hJ.1.trans (by rw [hT₀])
    have hCut₀ := (hCut (axis w) hsO hη'.ne' hz E hR).1
    dsimp only at hCut₀
    change F (axis w,0) = j 1 (axisPair w) ∧ U (axis w,0) = j 1 (axisPair w) ∧
      Q (axis w,0) = coeff (axisPair w)
    have hEqU : U (axis w,0) = j 1 (axisPair w) := by
      rw [hU0,hAmp₀.2] at hUf
      exact (eq_div_iff hη'.ne').2 (by simpa only [mul_comm] using hUf.symm)
    have hEqF : F (axis w,0) = U (axis w,0) := by
      rw [hRf,hUf,hAmp₀.1,hAmp₀.2] at hSame
      exact mul_left_cancel₀ hη'.ne' hSame
    refine ⟨hEqF.trans hEqU,hEqU,?_⟩
    dsimp only at hJ
    rw [hJ.1,hJ.2.1,hJ.2.2,hT₀] at hCut₀
    apply mul_left_cancel₀ (pow_ne_zero 2 hη'.ne')
    calc
      η^2 * Q (axis w,0) = _ := hCut₀
      _ = η^2 * coeff (axisPair w) := by
        let J (n : ℕ) := centralProperJet v Sφ n (axisPair w)
        change -J 1 * J 3 / 15 + c.gamma * (J 1)^4 / 30 + 4 * (J 2)^2 / 45 =
          η^2 * (-(J 1 / η) * (J 3 / η) / 15 + c.gamma * η^2 * (J 1 / η)^4 / 30 +
            4 * (J 2 / η)^2 / 45)
        field_simp [hη'.ne']
  have hCentre : Tendsto (fun s => ((axis (path s),0) : (Param × ℝ) × ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (w₀,0)) := hAxisT.prodMk_nhds tendsto_const_nhds
  have hRefF : F (w₀,0) = -1 :=
    tendsto_nhds_unique (hFC.tendsto.comp hCentre)
      ((hs₁.comp hPairT).congr' (hTrace.mono fun _ h => h.1.symm))
  have hRefU : U (w₀,0) = -1 :=
    tendsto_nhds_unique (hUC.tendsto.comp hCentre)
      ((hs₁.comp hPairT).congr' (hTrace.mono fun _ h => h.2.1.symm))
  have hRefQ : Q (w₀,0) = 2*shape/5 :=
    tendsto_nhds_unique (hQC.tendsto.comp hCentre)
      ((hCoeff.comp hPairT).congr' (hTrace.mono fun _ h => h.2.2.symm))
  obtain ⟨d,hd,r₀,hr₀,hUniform⟩ := seedLowCutFactors_eventually hFC hUC hQC
    (by rw [hRefF]; norm_num) (by rw [hRefU]; norm_num) (by rw [hRefQ]; positivity)
  have hUniformW := hAxisC.tendsto.eventually (hUniform.filter_mono (by rw [hAxis₀]))
  have hDom : ∀ᶠ w in 𝓝 w₀, axis w ∈ O :=
    hAxisC.tendsto.eventually (by rw [hAxis₀]; exact isOpen_ball.mem_nhds hO₀)
  let state (w : Param × ℝ) : Param × ℝ × ℝ := ((reparam w).1,0,w.2)
  let rim (w : Param × ℝ) := (seedIncoming_signedPsi e χ (state w))^2 * w.2
  have hState₀ : state w₀ = ((0,shape),0,0) := by
    simp only [state,hReparam₀,w₀]
  have hState : Continuous state :=
    (continuous_fst.comp hReparam).prodMk (continuous_const.prodMk continuous_snd)
  obtain ⟨P,hP,hP₀,hΨ,_,_,_,_,_⟩ := seedIncoming_registeredProfiles e G hFlow hLift χ shape
  have hPsi : ContinuousAt (seedIncoming_signedPsi e χ) (state w₀) := by
    rw [hState₀]
    exact hΨ.continuousOn.continuousAt (hP.mem_nhds hP₀)
  have hRimC : ContinuousAt rim w₀ :=
    ((hPsi.comp hState.continuousAt).pow 2).mul continuous_snd.continuousAt
  have hRim₀ : rim w₀ = 0 := by simp [rim,w₀]
  have hRimNear : ∀ᶠ w in 𝓝 w₀, rim w < min r₀ δ := by
    refine hRimC.eventually_lt continuousAt_const ?_
    rw [hRim₀]
    exact lt_min hr₀ hδ
  obtain ⟨a,ha,hBall⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ w in 𝓝 w₀, w ∈ W from hW.mem_nhds hW₀).and
      (hDom.and (hRimNear.and hUniformW)))
  let W' := ball w₀ a
  have hSub : W' ⊆ W := fun w hw => (hBall hw).1
  refine ⟨d,hd,k₀,hk₀,ε,hε,W',isOpen_ball,mem_ball_self ha,R,σ,
    hRC.mono (Set.prod_mono hSub Subset.rfl),hσC.mono (Set.prod_mono hSub Subset.rfl),
    hR.mono (Set.prod_mono (inter_subset_inter_left _ hSub) Subset.rfl),
    hσ.mono (Set.prod_mono (inter_subset_inter_left _ hSub) Subset.rfl),?_⟩
  intro w hw hb
  obtain ⟨hwW,hwO,hwRim,hwSize⟩ := hBall hw
  obtain ⟨_,E,hK,hPolar,hReads,_,hR₀,hσ₀,hGraph⟩ := hRaw w hwW hb
  refine ⟨E,hK,⟨hPolar,?_⟩,hR₀,hσ₀,hGraph⟩
  intro hwPos
  let η := (rimStrengthToAmplitude c w.1).1
  let D := E.realize hχ (seedLabel_spec c χ w.1)
  have hη' : 0 < η := Real.sqrt_pos.2 (div_pos hwPos (mul_pos Real.pi_pos c.gravity))
  have hRead (r : ℝ) (hr : r ∈ E.S) :
      D.k (0,r) = C.mixed (axis w,r) ∧
        (0 ≤ r → φr D r = C.radial (axis w,r) ∧ φu D r = C.transverse (axis w,r)) :=
    (hReads r hr).2
  have hRimEq : D.rim = rim w := by
    change E.rim = _
    rw [E.areal_rim]
    unfold rim state reparam seedIncoming_signedPsi seedIncoming_signedConformal
      singletonPsi singletonConformal
    rw [seedIncoming_signedAux_strength]
  have hCutCap : D.rim < min r₀ δ := by rwa [hRimEq]
  have hCutI (r : ℝ) (hr : r ∈ Icc 0 D.rim) : r ∈ I :=
    ⟨(neg_lt_zero.mpr hδ).trans_le hr.1,hr.2.trans_lt (hCutCap.trans_le (min_le_right _ _))⟩
  refine faceLowPolarBound_of_cutFactors (fun r => F (axis w,r))
    (fun r => U (axis w,r)) (fun r => Q (axis w,r)) ?_ ?_ ?_ ?_
  · intro r hr
    exact hwSize r ⟨hr.1,hr.2.trans (hCutCap.le.trans (min_le_left _ _))⟩
  · intro r hr
    exact ((hRead r (E.arc hr)).2 hr.1).1.trans (hAmp (axis w,r) ⟨hwO,hCutI r hr⟩).1
  · intro r hr
    exact ((hRead r (E.arc hr)).2 hr.1).2.trans (hAmp (axis w,r) ⟨hwO,hCutI r hr⟩).2
  · intro r hr
    exact (hCut (axis w) hwO hη'.ne' (seedLabel_spec c χ w.1) E hRead).2 r hr
      (hCutI r ⟨hr.1.le,hr.2⟩)

end QG.Scalar.Laboratory
