import QG.Scalar.Fields.Slices.ADMCompactSpeed
import QG.Scalar.Fields.Slices.ADMFramedWaitSharpSupport
import QG.Scalar.Fields.Peierls.WaitGaugeVanishing
import QG.Scalar.Fields.Slices.WaitReducedEinsteinGluing
import QG.Scalar.Fields.Slices.WaitSourceRegularity

/-! Signed compactly carried Green solutions on closed subslabs of a regular wait. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Fields
open ScalarModel
open QG.Scalar.Geometry.ADM (traceAdjust)
open QG.Scalar.Geometry.Gauge (matrixD matrixD_apply)
open private connectionDerivativeVariation metricSecond connectionNumeratorSecond inverseDerivativeVariation
  from QG.Scalar.Fields.Peierls.MetricWaveVariation

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K H : Set Four}

/-- Keep the same extended coefficients and frame on a smaller target. -/
def restrictTarget (A : ADMCompactExtension G N V K) (hHK : H ⊆ K) :
    ADMCompactExtension G N V H where
  inverseSpatial := A.inverseSpatial
  lapse := A.lapse
  shift := A.shift
  region := A.region
  compact := A.compact
  inverseSpatial_smooth := A.inverseSpatial_smooth
  lapse_smooth := A.lapse_smooth
  shift_smooth := A.shift_smooth
  inverseSpatial_pos := A.inverseSpatial_pos
  lapse_pos := A.lapse_pos
  near p hp := A.near p (hHK hp)
  outside := A.outside

/-- A compact forcing outside the signed datum does not propagate faster
than the uniform absolute ADM velocity bound. -/
theorem framed_zero_outside_source_ball (A : ADMCompactExtension G N V K)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → Four → ADMWaveSlot → ℝ} {f : ι → Function4}
    {C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4}
    {lo a b top R L : ℝ} (forward : Bool) (hla : lo < a) (hbt : b < top) (hL : 0 < L)
    (hC : ∀ i j, Continuous (C i j)) (hCK : ∀ i j, HasCompactSupport (C i j))
    (hspeed : ∀ p (v : Space3),
      (fun j => v j) ∈ admVelocities (A.inverseSpatial p)⁻¹ (A.lapse p) (A.shift p) → ‖v‖ ≤ L)
    (hz : ∀ i j, ContDiffOn ℝ ∞ (fun q => z i q j) (Ioo lo top ×ˢ univ))
    (he : ∀ q ∈ Ioo lo top ×ˢ (univ : Set Space3), A.FramedCoupledEquation f C z q)
    (h₀ : ∀ x i, z i ((if forward then a else b),x) = 0)
    (hforce : ∀ q : Four, R < ‖q.2‖ → ∀ i, f i q = 0)
    {p : Four} (hp : p.1 ∈ Icc a b)
    (hpR : R + L * (if forward then p.1-a else b-p.1) < ‖p.2‖) : ∀ i, z i p = 0 := by
  obtain ⟨M,hM,hBound⟩ := A.coupledBulk_bounded C hC hCK
  let v (q : Four) (i : ι × ADMWaveSlot) := z i.1 q i.2
  have hv (i : ι × ADMWaveSlot) : ContDiffOn ℝ 1 (fun q => v q i) (Ioo lo top ×ˢ univ) :=
    (hz i.1 i.2).of_le (by simp)
  have hv₀ (r : Space3) : v ((if forward then a else b),r) = 0 := by
    funext j
    exact congrFun (h₀ r j.1) j.2
  have h := A.framed_state_zero_outside_ball (A.coupledLower C) forward hla hbt hL hM
    hspeed hv (fun r _ => hv₀ r) (fun q hq hR i => ?_) (fun q _ => hBound q) hp hpR
  · exact fun i => funext fun j => congrFun h (i,j)
  · have hEq := (he q ⟨⟨hla.trans_le hq.1,hq.2.trans_lt hbt⟩,mem_univ _⟩).entry i
    have hF : admFrameForcing (A.lapse q) (f i.1 q) i.2 = 0 := by
      rw [hforce q hR]
      rcases i.2 with _ | (_ | j) <;> simp [admFrameForcing]
    simpa only [coupledPrincipal, coupledLower, Matrix.of_apply, v, hF, add_zero] using hEq

end ADMCompactExtension

private theorem reducedEquations_zero (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four) :
    ReducedEinsteinScalarEquations γ g 0 φ 0 p 0 0 := by
  have hD (j : Index) : d4 (0 : Function4) j = 0 := by
    funext r
    simp [d4]
  have hD' (j : Index) : d4 (fun _ : Four => (0 : ℝ)) j = 0 := hD j
  have hM (j : Index) : matrixD 0 j p = 0 := Matrix.ext fun i k => congrFun (hD j) p
  have hc (a i j : Index) : connectionVariation g 0 p a i j = 0 := by
    simp [connectionVariation, connectionNumerator, matrixD_apply, raise, d4]
  have hCd (k a i j : Index) : connectionDerivativeVariation g 0 p k a i j = 0 := by
    simp [connectionDerivativeVariation, connectionDerivativeVariationLower, inverseDerivativeVariation,
      connectionNumerator, connectionNumeratorSecond, hM, raise, metricSecond, hD, hD']
  have hU (q : Four) : scalarWaveGauge γ g 0 φ 0 q = 0 := by
    funext a
    have hc' (a i j : Index) : connectionVariation g 0 q a i j = 0 := by
      simp [connectionVariation, connectionNumerator, matrixD_apply, raise, d4]
    simp [scalarWaveGauge, contractedConnectionVariation, hc']
  have hG : loweredWaveGauge γ g 0 φ 0 = 0 := by
    funext q
    simp [loweredWaveGauge, hU]
  constructor
  · intro i j
    simp [metricScalarRicciVariation, ricciVariation, ricciVariationQuadratic, hc, hCd,
      waveGaugeCovariantDerivative, hG, d4]
  · simp [scalarWaveVariation, contractedConnectionVariation, hc, hU, box, raise, contract, hD, d4]

/-- A single signed local solution on the closed target slab. It solves the
actual reduced and Euler equations on the interior, has common signed zero
collar, and has exact causal support in the complete source locus. -/
theorem wait_exists_compactGreen_on_slab {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    (hgeom : ∀ {a b : ℝ}, Icc a b ⊆ interior d i →
      ∃ L, NearFlatADMStrip (Canonical.waitMetric e d i) (waitSpatialMetric e d i)
        (waitLapse e d i) (waitShift e d i) (Icc a b) L)
    (J : Source)
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    {a before after b R₀ : ℝ} (hab : a < before) (hba : before < after) (hbb : after < b)
    (hI : Icc a b ⊆ interior d i)
    (hdates : Prod.fst '' locus J ⊆ Ioo before after)
    (hsize : ∀ p ∈ locus J, ‖(p : Four).2‖ ≤ R₀) (forward : Bool) :
    ∃ (m : Metric4) (ψ : Function4) (R : ℝ),
      (∀ j k, ContDiffOn ℝ ∞ (fun q => m q j k) (interior d i ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ ψ (interior d i ×ˢ univ) ∧ (∀ p, (m p).IsSymm) ∧
      (∀ t ∈ (if forward then Iic before else Ici after), ∀ r : Space3,
        t ∈ interior d i → (m (t,r), ψ (t,r)) = 0) ∧
      (∀ p : Four, p.1 ∈ Icc a b → R < ‖p.2‖ → (m =ᶠ[𝓝 p] 0) ∧ (ψ =ᶠ[𝓝 p] 0)) ∧
      (∀ p : Four, p.1 ∈ Icc a b →
        ReducedEinsteinScalarEquations c.gamma (Canonical.waitMetric e d i) m
          (Canonical.waitScalar e d i) ψ p
          (reducedWaitRicciSource c (Canonical.waitMetric e d i) J p) (J.2 p)) ∧
      (∀ p : Four, p.1 ∈ Icc a b →
        loweredWaveGauge c.gamma (Canonical.waitMetric e d i) m (Canonical.waitScalar e d i) ψ p = 0) ∧
      (∀ p : Four, p.1 ∈ Ioo a b →
        HasDerivAt (fun v : ℝ => ScalarModel.fieldEq c (Canonical.waitMetric e d i + v • m)
          (Canonical.waitScalar e d i + v • ψ) p) (J.1 p,J.2 p) 0) ∧
      ∀ p : Four, p.1 ∈ Icc a b → (m p,ψ p) ≠ 0 →
        ∃ q ∈ locus J, if forward then Reaches (Canonical.waitMetric e d i) (interior d i) q p
          else Reaches (Canonical.waitMetric e d i) (interior d i) p q := by
  let lo := min 0 (waitTime d i)
  let top := max 0 (waitTime d i)
  let S := interior d i ×ˢ (univ : Set Space3)
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  have hab' : a ≤ b := (hab.trans (hba.trans hbb)).le
  have hlo : lo < a := (hI ⟨le_rfl,hab'⟩).1
  have htop : b < top := (hI ⟨hab',le_rfl⟩).2
  obtain ⟨s,hls,hsa⟩ := exists_between hlo
  obtain ⟨t,hbt,htt⟩ := exists_between htop
  let R := R₀ + 5 * (t-s) + 1
  let K := Icc s t ×ˢ Metric.closedBall (0 : Space3) (R+1)
  let H := Icc a b ×ˢ Metric.closedBall (0 : Space3) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hH : IsCompact H := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKS : K ⊆ S := fun p hp => ⟨⟨hls.trans_le hp.1.1,hp.1.2.trans_lt htt⟩,mem_univ _⟩
  have hHK : H ⊆ K := prod_mono (Icc_subset_Icc hsa.le hbt.le) (Metric.closedBall_subset_closedBall (by linarith))
  have hHnear (p : Four) (hp : p ∈ H) : ∀ᶠ q in 𝓝 p, q ∈ K := by
    refine Filter.mem_of_superset
      ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
        (show p ∈ Ioo s t ×ˢ Metric.ball (0 : Space3) (R+1) from
          ⟨⟨hsa.trans_le hp.1.1,hp.1.2.trans_lt hbt⟩,
            Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hp.2) (by linarith))⟩))
      (prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hgeomP (p : Four) (hp : p ∈ S) :
      ∃ L, NearFlatADMStrip g (waitSpatialMetric e d i) (waitLapse e d i)
        (waitShift e d i) (Icc p.1 p.1) L :=
    hgeom (by simpa only [Icc_self, singleton_subset_iff] using hp.1)
  obtain ⟨A, _, hspeed⟩ := exists_admCompactExtension_speedBound hS hK hKS
    (wait_inverseSpatial_smooth e hd hi) (waitWaveCoefficient_smooth e hd hi .lapse)
    (fun j => waitWaveCoefficient_smooth e hd hi (.shift j))
    (fun p hp => (hgeomP p hp).choose_spec.positive p ⟨le_rfl,le_rfl⟩)
    (fun p hp => (hgeomP p hp).choose_spec.lapse p ⟨le_rfl,le_rfl⟩)
    (fun p hp => (hgeomP p hp).choose_spec.shift p ⟨le_rfl,le_rfl⟩)
    (fun p hp u => ((hgeomP p hp).choose_spec.spatial p ⟨le_rfl,le_rfl⟩ u).1)
  obtain ⟨φ',hφ',hφ'K,_,hφ'near⟩ :=
    exists_admCompactScalarSource hS hK hKS (waitWaveCoefficient_smooth e hd hi .scalar)
  let Jcov := reducedWaitRicciSource c A.metric J
  have hJcov := reducedWaitRicciSource_smooth_compact_on_extension (c := c) (g := A.metric) hJ A.metric_smooth A.metric_det_ne
  have hJcovSymm (p : Four) : (Jcov p).IsSymm := by
    rw [show Jcov p = (-1 / 2 : ℝ) • reducedWaitMetricForce c A.metric J p from reducedWaitRicciSource_eq ..]
    exact (reducedWaitMetricForce_symm c A.metric J p
      (QG.Scalar.Geometry.ADM.assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (A.inverseSpatial_pos p).inv.1))
      (hJ.1.2.2 p)).smul _
  have hzero (v : ℝ) (hv : v ∈ if forward then Icc lo before else Icc after top) (r : Space3) :
      Jcov (v,r) = 0 ∧ J.2 (v,r) = 0 := by
    have hn : (v,r) ∉ locus J := by
      intro hp
      have htime := hdates ⟨(v,r),hp,rfl⟩
      cases forward
      · exact (not_lt_of_ge hv.1) htime.2
      · exact (not_lt_of_ge hv.2) htime.1
    exact ⟨reducedWaitRicciSource_zero_off c A.metric hn, (source_off_locus hn).2⟩
  obtain ⟨z,_,hz,he,hz₀,_,hreduced⟩ := A.exists_framedReducedEinsteinScalar_of_zeroCollar
    (J := Jcov) (F := J.2) forward (hlo.trans hab) hba.le (hbb.trans htop) c.gamma hφ' hφ'K
    (fun j k => (hJcov j k).1) (fun j k => (hJcov j k).2) hJcovSymm
    (completeSource_scalar_smooth hJ) hJ.2.1 hzero
  let m := reducedSymmetricMetric (fun j q => z j q none)
  let ψ : Function4 := fun q => z none q none
  have hm (j k : Index) : ContDiffOn ℝ ∞ (fun q => m q j k) S := hz _ _
  have hψ : ContDiffOn ℝ ∞ ψ S := hz _ _
  have hms (q : Four) : (m q).IsSymm := reducedSymmetricMetric_symm _ q
  have hsign {s' t' : ℝ} (hs' : s' ∈ Icc lo before) (ht' : t' ∈ Icc after top) (r : Space3) (j) :
      z j ((if forward then s' else t'),r) = 0 := by
    cases forward
    · exact hz₀ t' ht' r j
    · exact hz₀ s' hs' r j
  have hs₀ : s ∈ Icc lo before := ⟨hls.le,(hsa.trans hab).le⟩
  have ht₀ : t ∈ Icc after top := ⟨(hbb.trans hbt).le,htt.le⟩
  have ha₀ : a ∈ Icc lo before := ⟨hlo.le,hab.le⟩
  have hb₀ : b ∈ Icc after top := ⟨hbb.le,htop.le⟩
  have hforce (q : Four) (hq : R₀ < ‖q.2‖) (j : ReducedEinsteinScalarSlot) :
      reducedSymmetricBoxSource (Jcov q) (J.2 q) j = 0 := by
    have hn : q ∉ locus J := fun h => (not_lt_of_ge (hsize q h)) hq
    cases j <;> simp [reducedSymmetricBoxSource, reducedWaitRicciSource_zero_off c A.metric hn,
      (source_off_locus hn).2, Jcov]
  have houter {q : Four} (hq : q.1 ∈ Icc s t) (hqr : R₀ + 5 * (t-s) < ‖q.2‖) :
      ∀ j, z j q = 0 := by
    refine A.framed_zero_outside_source_ball forward hls htt (by norm_num : (0:ℝ) < 5) ?_ ?_
      hspeed hz he (hsign hs₀ ht₀) hforce hq ?_
    · exact fun j k => (A.reducedLower_smoothCompact c.gamma hφ' hφ'K _ _ _ j k).1.continuous
    · exact fun j k => (A.reducedLower_smoothCompact c.gamma hφ' hφ'K _ _ _ j k).2
    · have htime : (if forward then q.1-s else t-q.1) ≤ t-s := by
        cases forward
        · exact sub_le_sub_left hq.1 _
        · exact sub_le_sub_right hq.2 _
      linarith only [mul_le_mul_of_nonneg_left htime (by norm_num : (0:ℝ) ≤ 5), hqr]
  have hout (q : Four) (hq : q.1 ∈ Icc a b) (hqr : R₀ + 5 * (t-s) < ‖q.2‖) :
      ∀ᶠ r in 𝓝 q, ∀ j, z j r = 0 := by
    have ht : ∀ᶠ r : Four in 𝓝 q, r.1 ∈ Ioo s t :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨hsa.trans_le hq.1,hq.2.trans_lt hbt⟩
    have hx : ∀ᶠ r : Four in 𝓝 q, R₀ + 5 * (t-s) < ‖r.2‖ :=
      (isOpen_lt continuous_const continuous_snd.norm).mem_nhds hqr
    filter_upwards [ht,hx] with r hr hx
    exact houter (Ioo_subset_Icc_self hr) hx
  have hout' (q : Four) (hq : q.1 ∈ Icc a b) (hqr : R₀ + 5 * (t-s) < ‖q.2‖) :
      (m =ᶠ[𝓝 q] 0) ∧ (ψ =ᶠ[𝓝 q] 0) := by
    have hh := hout q hq hqr
    exact ⟨hh.mono fun p hp => Matrix.ext fun i j => congrFun (hp (some (symmetricMetricSlot i j))) none,
      hh.mono fun p hp => congrFun (hp none) none⟩
  have hR (q : Four) (hq : q.1 ∈ Icc a b) (hqH : q ∉ H) : R < ‖q.2‖ := by
    by_contra! hR
    exact hqH ⟨hq, by simpa [Metric.mem_closedBall, dist_zero_right] using hR⟩
  have hActual (q : Four) (hq : q ∈ K) :
      ReducedEinsteinScalarEquations c.gamma g m φ ψ q (reducedWaitRicciSource c g J q) (J.2 q) := by
    have hnear := wait_admCompactExtension_metric_near e hd hi hKS A hq
    have hsrc : Jcov q = reducedWaitRicciSource c g J q := by
      change reducedWaitRicciSource c A.metric J q = reducedWaitRicciSource c g J q
      exact congrArg (fun M : Tensor => (-c.gamma) • traceAdjust M (M * J.1 q * M))
        (show A.metric q = g q from hnear.eq_of_nhds)
    rw [← hsrc]
    have hqn : S ∈ 𝓝 q := hS.mem_nhds (hKS hq)
    exact (hreduced q (hKS hq)).congr_background hnear (hφ'near q hq)
      (fun j k => ((A.metric_smooth j k).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt)
      (fun j k => ((hm j k).contDiffAt hqn).of_le (by simp))
      (isUnit_iff_ne_zero.mpr (A.metric_det_ne q)) (hφ'.differentiable (by simp) q)
      ((hψ.contDiffAt hqn).differentiableAt (by simp))
  have hgauge := wait_loweredWaveGauge_zero_on_slab e hd hi hH (hHK.trans hKS)
    (A.restrictTarget hHK) hm (fun q _ => hms q) hψ hJ
    (fun q hq => (hHnear q hq).mono fun r hr j k => (hActual r hr).metric j k)
    (fun q hq => (hActual q (hHK hq)).scalar)
    forward hab' hI (by norm_num : (0:ℝ) < 5) hspeed ?_ ?_
  · have hRestricted (p : Four) (hp : p.1 ∈ Icc a b) :
        ReducedEinsteinScalarEquations c.gamma g m φ ψ p (reducedWaitRicciSource c g J p) (J.2 p) := by
      by_cases h : p ∈ H
      · exact hActual p (hHK h)
      · have hpR := hR p hp h
        have hlength : 0 ≤ t-s := sub_nonneg.mpr (hsa.trans_le (hab'.trans hbt.le)).le
        have hRr : R₀ ≤ R := by unfold R; linarith
        have hn : p ∉ locus J := fun h => (not_lt_of_ge (hsize p h)) (hRr.trans_lt hpR)
        rw [reducedWaitRicciSource_zero_off c g hn, (source_off_locus hn).2]
        obtain ⟨hm₀,hψ₀⟩ := hout' p hp (by unfold R at hpR; linarith)
        exact (reducedEquations_zero c.gamma g φ p).congr_variation hm₀.symm hψ₀.symm
    refine ⟨m,ψ,R,hm,hψ,hms,?_,?_,hRestricted,hgauge,?_,?_⟩
    · intro v hv r htime
      have hv' : v ∈ if forward then Icc lo before else Icc after top := by
        cases forward
        · exact ⟨hv,htime.2.le⟩
        · exact ⟨htime.1.le,hv⟩
      exact Prod.ext (Matrix.ext fun j k => congrFun (hz₀ v hv' r (some (symmetricMetricSlot j k))) none)
        (congrFun (hz₀ v hv' r none) none)
    · exact fun q hq hqr => hout' q hq (by unfold R at hqr; linarith)
    · intro p hp
      have hp' := Ioo_subset_Icc_self hp
      have hpS := hS.mem_nhds (show p ∈ S from ⟨hI hp',mem_univ _⟩)
      have hgerm : loweredWaveGauge c.gamma g m φ ψ =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hp] with q hq
        exact hgauge q (Ioo_subset_Icc_self hq)
      exact wait_hasDerivAt_fieldEq_of_reduced_zero_gauge e hd hi (hI hp')
        (fun j k => ((hm j k).contDiffAt hpS).of_le (by simp))
        ((hψ.contDiffAt hpS).of_le (by simp)) hgerm (hRestricted p hp')
    · obtain ⟨L,hG⟩ := hgeom hI
      refine fun p hp hpz => A.reducedEinsteinScalar_reaches_on_wait e hd hi forward hlo htop hI hG
        J (fun q hq => reducedWaitRicciSource_zero_off c A.metric hq) hφ' hφ'K hz he
        (hsign ha₀ hb₀) (fun q hq hqK => ?_) hp hpz
      have hqr := hR q hq (fun h => hqK (hHK h))
      exact hout q hq (by unfold R at hqr; linarith)
  · intro r
    have ht : ∀ᶠ q : Four in 𝓝 ((if forward then a else b),r),
        q.1 ∈ (if forward then Ioo lo before else Ioo after top) := by
      cases forward
      · exact (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨hbb,htop⟩
      · exact (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨hlo,hab⟩
    have hzero_near : ∀ᶠ q : Four in 𝓝 ((if forward then a else b),r), ∀ j, z j q = 0 := by
      filter_upwards [ht] with q hq j
      have h' : q.1 ∈ if forward then Icc lo before else Icc after top := by
        cases forward <;> exact Ioo_subset_Icc_self hq
      exact hz₀ q.1 h' q.2 j
    exact ⟨hzero_near.mono fun q h => Matrix.ext fun j k => congrFun (h _) none,
      hzero_near.mono fun q h => congrFun (h none) none⟩
  · exact fun q hq hqH => hout' q hq (by have h := hR q hq hqH; unfold R at h; linarith)

end QG.Scalar.Fields
