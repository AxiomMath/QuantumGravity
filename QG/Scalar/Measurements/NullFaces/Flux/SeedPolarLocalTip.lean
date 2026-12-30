import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMoment
import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments

/-! The regular vertex constants of the local curved momentum. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex QuotientPoint angular polarA
  radialMap polarFrame sphereGradient readScalar)
open QG.Canonical.Null (Diamond φr φu rawEven tangentMix polarGauge)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private seedBondi_tensor_smooth_at from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiNormalizedLie
open private flatRicci_metricPair_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private metricPair_scale_right sphereGradient_component_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private flatFacePolar_continuousWithinAt_tip from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Signed regular germs for the lapse, radius times shift, and clock entry
before multiplication by radius. -/
private theorem SeedDiamondRawInputs.projectedMomentum_tipRows
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {ξ : Four → Four} {v : Source}, polarGauge D.q D.patch ξ v →
      ∀ (H : Harmonics) (j : ModeIndex),
        ∃ δ > 0, ∃ L M C : ℝ → ℝ,
          ContDiffAt ℝ 2 L 0 ∧ ContDiffAt ℝ 2 M 0 ∧ ContDiffAt ℝ 2 C 0 ∧
          ∀ r ∈ Ioo 0 δ,
            seedProjectedLapse D H j v.1 r = L r ∧
              seedProjectedShift D H j v.1 r = M r/r ∧
              seedProjectedClock D H j v.1 r = r*C r-D.V (0,r)*L r := by
  intro D ξ v hGauge H j
  obtain ⟨_,δ,hδ,_,_,_,hSub,_,_,hMetric,_,_,_⟩ := hGauge
  obtain ⟨F,hF,hEq⟩ := hMetric
  let t := seedBondiRayTangent P.q (1,0)
  let u := seedBondiRayTangent P.q (0,1)
  let w (i : Axis) := seedBondiScreen P.q (axis i)
  let k (r : ℝ) := D.k (0,r)
  let lapse (p : FlatFaceRayPoint) := metricPair (F p) (t p) (u p) * H.atMode j p.2
  let clock (p : FlatFaceRayPoint) := metricPair (F p) (t p) (t p) * H.atMode j p.2
  let mix (p : FlatFaceRayPoint) := ∑ i : Axis,
    metricPair (F p) (t p) (w i p) * sphereGradient (H.atMode j) p.2 i
  let ℓ (r : ℝ) := ∫ n : Angle, lapse ((0,r),n.val) ∂solid
  let C₀ (r : ℝ) := ∫ n : Angle, clock ((0,r),n.val) ∂solid
  let M₀ (r : ℝ) := ∫ n : Angle, mix ((0,r),n.val) ∂solid
  have h0 : ((0 : ℝ),0) ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
  have hP (n : Angle) : ((0,0),n.val) ∈ seedAxis_region P.U P.S := ⟨h0,mem_univ _⟩
  have hC (n : Angle) (v w : FlatFaceRayPoint → Four)
      (hv : ContDiffAt ℝ 2 v ((0,0),n.val)) (hw : ContDiffAt ℝ 2 w ((0,0),n.val)) :
      ContDiffAt ℝ 2 (fun p => metricPair (F p) (v p) (w p)) ((0,0),n.val) :=
    flatRicci_metricPair_contDiffAt
      (seedBondi_tensor_smooth_at.mp (hF n.val (mem_sphere_zero_iff_norm.mp n.property)
        0 ⟨neg_lt_zero.mpr hδ,hδ⟩ 2)) hv hw
  have hOpen := seedAxis_region_open P.open_u P.open_s
  have ht (n : Angle) := (P.bondiRayTangent_smooth (1,0) 2).contDiffAt (hOpen.mem_nhds (hP n))
  have hu (n : Angle) := (P.bondiRayTangent_smooth (0,1) 2).contDiffAt (hOpen.mem_nhds (hP n))
  have hw (n : Angle) (i : Axis) := (P.bondiScreen_smooth (axis i) 2).contDiffAt (hOpen.mem_nhds (hP n))
  have hY (n : Angle) : ContDiffAt ℝ 2 (fun p : FlatFaceRayPoint => H.atMode j p.2) ((0,0),n.val) :=
    (H.smooth j.degree j.component 2).contDiffAt.comp _ contDiffAt_snd
  have hL := seedTrace_integral_smoothAt (E := lapse) 2
    (fun n => (hC n t u (ht n) (hu n)).mul (hY n))
  have hT := seedTrace_integral_smoothAt (E := clock) 2
    (fun n => (hC n t t (ht n) (ht n)).mul (hY n))
  have hM := seedTrace_integral_smoothAt (E := mix) (a := (0,0)) 2 (by
    intro n
    have hn : n.val ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
    exact ContDiffAt.sum fun i _ => (hC n t (w i) (ht n) (hw n i)).mul
      (((sphereGradient_component_smooth (H.smooth j.degree j.component 4) i hn).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ 3)).comp (((0,0),n.val) : FlatFaceRayPoint) contDiffAt_snd))
  have hLine : ContDiffAt ℝ 2 (fun r : ℝ => ((0,r) : QuotientPoint)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hk : ContDiffAt ℝ 2 k 0 :=
    ((contDiffOn_infty.mp P.fields.smooth.1 2).contDiffAt
      ((P.open_u.prod P.open_s).mem_nhds h0)).comp 0 hLine
  have hk0 : k 0 ≠ 0 := (P.fields.k_pos _ h0).ne'
  refine ⟨δ,hδ,fun r => -ℓ r/k r,fun r => -M₀ r/angular j,fun r => -C₀ r/k r,
    (hL.comp 0 hLine).neg.div hk hk0,(hM.comp 0 hLine).neg.div_const _,
    (hT.comp 0 hLine).neg.div hk hk0,?_⟩
  intro r hr
  have hp' : ((0 : ℝ),r) ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ := ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hr⟩
  have hp := hSub hp'
  have hq : ((0 : ℝ),r) ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hF' (n : Angle) : F ((0,r),n.val) = v.1 (radialMap D.q (0,r) n.val) :=
    hEq (0,r) hp' n.val (mem_sphere_zero_iff_norm.mp n.property)
  have hTangent (n : Space3) (s : QuotientPoint) :
      polarFrame D.q (0,r) n s 0 = seedBondiRayTangent P.q s ((0,r),n) :=
    P.bondiRayTangent_eq (0,r) s n
  have hl : seedProjectedLapse D H j v.1 r = -ℓ r/k r := by
    unfold seedProjectedLapse readScalar
    rw [div_eq_mul_inv]
    dsimp only [ℓ]
    rw [← integral_neg,← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun n => ?_
    change (-metricPair (v.1 (radialMap D.q (0,r) n.val)) (polarFrame D.q (0,r) n.val (1,0) 0)
        (polarFrame D.q (0,r) n.val (0,1) 0) / k r)*H.atMode j n.val =
      -(lapse ((0,r),n.val))*(k r)⁻¹
    rw [← hF' n,hTangent,hTangent]
    unfold lapse t u
    ring
  refine ⟨hl,?_,?_⟩
  · have hm : (∫ n : Angle, ∑ i : Axis, tangentMix D v.1 (0,r) n.val (1,0) i *
        sphereGradient (H.atMode j) n.val i ∂solid) = r*M₀ r := by
      dsimp only [M₀]
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun n => ?_
      dsimp only [mix]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold tangentMix
      rw [← hF' n,hTangent,show polarFrame D.q (0,r) n.val 0 (axis i) = r • w i ((0,r),n.val)
        from P.bondiScreen_eq hq n.val (axis i),metricPair_scale_right]
      ring
    rw [seedProjectedShift,hm]
    field_simp [hr.1.ne']
  · unfold seedProjectedClock
    rw [hl]
    congr 1
    have he : (readScalar H j (fun n => metricPair (v.1 (radialMap D.q (0,r) n))
        (polarFrame D.q (0,r) n (1,0) 0) (polarFrame D.q (0,r) n (1,0) 0))) = C₀ r := by
      unfold readScalar C₀
      exact integral_congr_ae (.of_forall fun n => by
        change metricPair (v.1 (radialMap D.q (0,r) n.val)) _ _ * _ = _
        simp only [← hF' n,hTangent,clock,t])
    rw [he]
    ring

/-- Both local integration constants vanish by the Cartesian vertex germs.
The singular shift is handled via the signed extension of radius times shift. -/
theorem SeedDiamondRawInputs.projectedMomentum_vertex
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {ξ : Four → Four} {v : Source}, polarGauge D.q D.patch ξ v →
      ∀ (H : Harmonics) (j : ModeIndex) {Y : ℝ → Duo}, ContinuousAt Y 0 →
        (∀ r ∈ Ioc 0 D.rim, Y r = rawEven D H v j r) →
        seedProjectedMomentum D H j v 0 = 0 ∧
          ContinuousWithinAt (seedProjectedMomentum D H j v) (Ici 0) 0 := by
  intro D ξ v hGauge H j Y hY hYEq
  obtain ⟨δ,hδ,L,M,C,hL,hM,hC,hRows⟩ := P.projectedMomentum_tipRows hχ hz hGauge H j
  let N := seedProjectedMomentum D H j v
  let a := angular j
  let k (r : ℝ) := D.k (0,r)
  let V (r : ℝ) := D.V (0,r)
  let Q (r : ℝ) := flatFacePolarMetricQ M r / k r
  let N₁ (r : ℝ) := a/c.gamma*(Q r+r^2*L r)+polarA c a*r*Y r 0
  let N₂ (r : ℝ) := (2*r*φu D r - V r*φr D r)*Y r 1 -
    2/c.gamma*(r*C r + a*r*M r - 2*V r*L r)
  have h00 : ((0 : ℝ),0) ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
  have hAt := (P.open_u.prod P.open_s).mem_nhds h00
  have hLine : ContDiffAt ℝ 1 (fun r : ℝ => ((0,r) : QuotientPoint)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hk : ContinuousAt k 0 := (((contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt
    hAt).comp 0 hLine).continuousAt
  have hk0 : k 0 ≠ 0 := (P.fields.k_pos _ h00).ne'
  have hV : ContinuousAt V 0 := (((contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt
    hAt).comp 0 hLine).continuousAt
  have hV0 : V 0 = 0 := (P.fields.vertex 0 P.zero_u).2.2.2.2
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hU : ContinuousAt (φu D) 0 := (((contDiffOn_infty.mp hU 1).contDiffAt hAt).comp 0 hLine).continuousAt
  have hF : ContinuousAt (φr D) 0 := (((contDiffOn_infty.mp hF 1).contDiffAt hAt).comp 0 hLine).continuousAt
  have hMd : ContinuousAt (deriv M) 0 := by
    have hd := (hM.fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact hd.continuousAt
  have hQ : ContinuousAt Q 0 := ((continuousAt_id.pow 2).mul
    ((continuousAt_id.mul hMd).sub hM.continuousAt)).div hk hk0
  have hY' (i : Fin 2) : ContinuousAt (fun r => Y r i) 0 := continuousAt_pi.mp hY i
  have hN₁ : ContinuousAt N₁ 0 := ((hQ.add ((continuousAt_id.pow 2).mul hL.continuousAt)).const_mul
    (a/c.gamma)).add ((continuousAt_id.const_mul (polarA c a)).mul (hY' 0))
  have hN₂ : ContinuousAt N₂ 0 := ((((continuousAt_id.const_mul 2).mul hU).sub
    (hV.mul hF)).mul (hY' 1)).sub (((continuousAt_id.mul hC.continuousAt).add
      ((continuousAt_id.const_mul a).mul hM.continuousAt)).sub
      ((hV.const_mul 2).mul hL.continuousAt) |>.const_mul (2/c.gamma))
  have hV0' : D.V (0,0) = 0 := hV0
  have hNC : N 0 = 0 := by
    ext i
    fin_cases i <;> simp [N,seedProjectedMomentum,seedProjectedClock,hV0']
  have hDiff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ M r :=
    (hM.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp hDiff
  let ρ := min (min δ ε) D.rim
  have hρ : 0 < ρ := lt_min (lt_min hδ hε) P.rim_pos
  have hAgree (r : ℝ) (hr : r ∈ Ioo 0 ρ) : N r 0 = N₁ r ∧ N r 1 = N₂ r := by
    have h' : r ∈ Ioo 0 δ := ⟨hr.1,hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hR : r ∈ Ioc 0 D.rim := ⟨hr.1,hr.2.le.trans (min_le_right _ _)⟩
    have hM' : DifferentiableAt ℝ M r := hNear (by
      simpa [Real.dist_eq,abs_of_pos hr.1] using
        hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤ ε))
    have he : seedProjectedShift D H j v.1 =ᶠ[𝓝 r] fun s => M s/s :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds h') fun s hs => (hRows s hs).2.1
    have hq := flatFacePolarMetricQ_eq hr.1.ne' hM'
    obtain ⟨hl,hm,hc⟩ := hRows r h'
    have hy := hYEq r hR
    constructor
    · change a/c.gamma*(r^4*deriv (seedProjectedShift D H j v.1) r/k r +
        r^2*seedProjectedLapse D H j v.1 r) + polarA c a*r*rawEven D H v j r 0 = N₁ r
      rw [he.deriv_eq,← hq,hl,← hy]
    · change (2*r*φu D r - V r*φr D r)*rawEven D H v j r 1 -
        2/c.gamma*(seedProjectedClock D H j v.1 r + a*r^2*seedProjectedShift D H j v.1 r -
          V r*seedProjectedLapse D H j v.1 r) = N₂ r
      rw [hc,hm,hl,← hy]
      dsimp only [N₂,V]
      field_simp [hr.1.ne']
      ring
  change N 0 = 0 ∧ ContinuousWithinAt N (Ici 0) 0
  refine ⟨hNC,continuousWithinAt_pi.mpr ?_⟩
  rw [Fin.forall_fin_two]
  exact ⟨flatFacePolar_continuousWithinAt_tip hρ (by simp [hNC,N₁,Q,flatFacePolarMetricQ])
      (fun s hs => (hAgree s hs).1) hN₁,
    flatFacePolar_continuousWithinAt_tip hρ (by simp [hNC,N₂,hV0])
      (fun s hs => (hAgree s hs).2) hN₂⟩

end QG.Scalar.Laboratory
