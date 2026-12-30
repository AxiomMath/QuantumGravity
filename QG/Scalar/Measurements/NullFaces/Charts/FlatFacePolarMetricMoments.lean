import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension

/-! The literal flat Bondi metric coefficients have the regular tip
values needed by the integrated constraints. -/

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory
open ScalarModel
open ScalarModel.Null (Harmonics ModeIndex angular readScalar sphereGradient QuotientPoint radialMap polarFrame Completion Seed)
open QG.Canonical.Null (Diamond polarGauge)
open private facePolar_solidContDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension
open private sphereGradient_component_smooth metricPair_scale_right from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private vacuum_polar from QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def flatFaceClockVector : Four := (-1,0)
private def flatFaceRadialVector (n : Space3) : Four := (-1,n)
private def flatFaceUnitAngular (n : Space3) (i : Axis) : Four :=
  (0,axis i - ⟪n,axis i⟫_ℝ • n)

/-- The unweighted vacuum metric reads, in order `(ℓ,rU,v/r+ℓ)`.
On the flat chart the clock vector and the angular screen divided by
the radius have regular signed extensions. -/
def flatFacePolarMetricRows {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ}
    (D : Diamond e b (0 : Label)) (H : Harmonics) (j : ModeIndex) (V : Metric4)
    (r : ℝ) : ℝ × ℝ × ℝ :=
  let M (n : Space3) := V (radialMap D.q (0,r) n)
  (-readScalar H j (fun n => metricPair (M n) flatFaceClockVector (flatFaceRadialVector n)),
    -(∫ n : Angle, ∑ i : Axis, metricPair (M n.val) flatFaceClockVector
      (flatFaceUnitAngular n.val i) * sphereGradient (H.atMode j) n.val i ∂solid) / angular j,
    -readScalar H j (fun n => metricPair (M n) flatFaceClockVector flatFaceClockVector))

private def flatFacePolarTipRows (H : Harmonics) (j : ModeIndex)
    (U : QuotientPoint × Space3 → Tensor) (r : ℝ) : ℝ × ℝ × ℝ :=
  (-readScalar H j (fun n => metricPair (U ((0,r),n)) flatFaceClockVector (flatFaceRadialVector n)),
    -(∫ n : Angle, ∑ i : Axis, metricPair (U ((0,r),n.val)) flatFaceClockVector
      (flatFaceUnitAngular n.val i) * sphereGradient (H.atMode j) n.val i ∂solid) / angular j,
    -readScalar H j (fun n => metricPair (U ((0,r),n)) flatFaceClockVector flatFaceClockVector))

private theorem flatFacePolarTipRows_smooth (H : Harmonics) (j : ModeIndex)
    {U : QuotientPoint × Space3 → Tensor}
    (hU : ∀ n : Angle, ContDiffAt ℝ 1 U ((0,0),n.val)) :
    ContDiffAt ℝ 1 (flatFacePolarTipRows H j U) 0 := by
  let L (a : QuotientPoint) := ∫ n : Angle, metricPair (U (a,n.val)) flatFaceClockVector
    (flatFaceRadialVector n.val) * H.atMode j n.val ∂solid
  let M (a : QuotientPoint) := ∫ n : Angle, ∑ i : Axis, metricPair (U (a,n.val)) flatFaceClockVector
    (flatFaceUnitAngular n.val i) * sphereGradient (H.atMode j) n.val i ∂solid
  let T (a : QuotientPoint) := ∫ n : Angle, metricPair (U (a,n.val)) flatFaceClockVector
    flatFaceClockVector * H.atMode j n.val ∂solid
  have hB (n : Angle) (w : QuotientPoint × Space3 → Four) (hw : ContDiffAt ℝ 1 w ((0,0),n.val)) :
      ContDiffAt ℝ 1 (fun p => metricPair (U p) flatFaceClockVector (w p)) ((0,0),n.val) := by
    let e : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
    have hE (i k : Index) : ContDiffAt ℝ 1 (fun p => U p i k) ((0,0),n.val) :=
      contDiffAt_pi.mp (contDiffAt_pi.mp (e.comp_contDiffAt_iff.mpr (hU n)) i) k
    simp only [metricPair]
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => ?_
    simpa only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] using
      ((hE i k).mul contDiffAt_const).mul ((QG.Scalar.Geometry.Gauge.coordinate k).contDiff.contDiffAt.comp
        ((0,0),n.val) hw)
  have hBasis (n : Angle) : ContDiffAt ℝ 1 (fun p : QuotientPoint × Space3 => H.atMode j p.2)
      ((0,0),n.val) := (H.smooth j.degree j.component 1).contDiffAt.comp ((0,0),n.val) contDiffAt_snd
  have hL : ContDiffAt ℝ 1 L (0,0) := by
    refine facePolar_solidContDiffAt (F := fun p =>
      metricPair (U p) flatFaceClockVector (flatFaceRadialVector p.2) * H.atMode j p.2) ?_
    exact fun n => (hB n _ (contDiffAt_const.prodMk contDiffAt_snd)).mul (hBasis n)
  have hM : ContDiffAt ℝ 1 M (0,0) := by
    refine facePolar_solidContDiffAt (F := fun p => ∑ i : Axis,
      metricPair (U p) flatFaceClockVector (flatFaceUnitAngular p.2 i) *
        sphereGradient (H.atMode j) p.2 i) ?_
    intro n
    have hn : n.val ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
    refine ContDiffAt.sum fun i _ => (hB n _ ?_).mul ?_
    · exact contDiffAt_const.prodMk
        (contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd))
    · exact ((sphereGradient_component_smooth (H.smooth j.degree j.component 4) i hn).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ 3)).comp (((0,0),n.val) : QuotientPoint × Space3) contDiffAt_snd
  have hT : ContDiffAt ℝ 1 T (0,0) := by
    refine facePolar_solidContDiffAt (F := fun p =>
      metricPair (U p) flatFaceClockVector flatFaceClockVector * H.atMode j p.2) ?_
    exact fun n => (hB n _ contDiffAt_const).mul (hBasis n)
  have hLine : ContDiffAt ℝ 1 (fun r : ℝ => ((0,r) : QuotientPoint)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ((hL.comp 0 hLine).neg).prodMk
    (((hM.comp 0 hLine).neg.div_const (angular j)).prodMk ((hT.comp 0 hLine).neg))

/-- On a literal vacuum cut, the rows are exactly the original quotient
(ur,uA,uu) reads, with angular vector lengths restored. -/
theorem SeedDiamondRawInputs.vacuum_polarMetricRows_physical {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (j : ModeIndex) (V : Metric4) :
    let D := P.realize hχ hz
    ∀ r ∈ Ioc 0 D.rim,
      let W := flatFacePolarMetricRows D H j V r
      W.1 = -readScalar H j (fun n => metricPair (V (radialMap D.q (0,r) n))
        (polarFrame D.q (0,r) n (1,0) 0) (polarFrame D.q (0,r) n (0,1) 0)) ∧
      r*W.2.1 = -(∫ n : Angle, ∑ i : Axis,
        QG.Canonical.Null.tangentMix D V (0,r) n.val (1,0) i *
          sphereGradient (H.atMode j) n.val i ∂solid) / angular j ∧
      W.2.2 = -readScalar H j (fun n => metricPair (V (radialMap D.q (0,r) n))
        (polarFrame D.q (0,r) n (1,0) 0) (polarFrame D.q (0,r) n (1,0) 0)) := by
  intro D r hr W
  have hGeom := P.vacuum_face hχ hz
  obtain ⟨δ,hδ,hU,hChart⟩ := P.vacuum_chart
  have hRS : r ∈ P.S := P.arc (P.vacuum_rim.symm ▸ hGeom.rim ▸ Ioc_subset_Icc_self hr)
  have hPos : ((0,r) : QuotientPoint) ∈ Ioo (-δ) δ ×ˢ (P.S ∩ Ioi 0) :=
    ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hRS,hr.1⟩
  have hClock (n : Space3) : polarFrame D.q (0,r) n (1,0) 0 = flatFaceClockVector := by
    change polarFrame P.q (0,r) n (1,0) 0 = flatFaceClockVector
    simpa [flatFaceClockVector] using vacuum_polar P hChart hPos n (1,0)
  have hRad (n : Space3) : polarFrame D.q (0,r) n (0,1) 0 = flatFaceRadialVector n := by
    change polarFrame P.q (0,r) n (0,1) 0 = flatFaceRadialVector n
    simpa [flatFaceRadialVector] using vacuum_polar P hChart hPos n (0,1)
  have hAng (n : Space3) (i : Axis) : polarFrame D.q (0,r) n 0 (axis i) =
      r • flatFaceUnitAngular n i := by
    have hq := (hGeom.incoming r (hGeom.rim ▸ Ioc_subset_Icc_self hr)).1
    change D.q (0,r) = _ at hq
    simp [polarFrame,flatFaceUnitAngular,hq]
  refine ⟨by simp only [W,flatFacePolarMetricRows,hClock,hRad], ?_,
    by simp only [W,flatFacePolarMetricRows,hClock]⟩
  simp only [W,flatFacePolarMetricRows, QG.Canonical.Null.tangentMix,hClock,hAng]
  rw [← mul_div_assoc, mul_neg, ← integral_const_mul]
  apply congrArg (fun z : ℝ => -z/angular j)
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [metricPair_scale_right, mul_assoc]

/-- The three normalized metric rows admit one signed C¹ extension at
the tip for the actual polar-limited moved variation. -/
theorem flatFacePolarMetricRows_tip {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {D : Diamond e b (0 : Label)}
    {ξ : Four → Four} {v : Source} (hGauge : polarGauge D.q D.patch ξ v)
    (H : Harmonics) (j : ModeIndex) :
    ∃ δ > 0, ∃ Z : ℝ → ℝ × ℝ × ℝ, ContDiffAt ℝ 1 Z 0 ∧
      EqOn Z (flatFacePolarMetricRows D H j v.1) (Ioo 0 δ) := by
  obtain ⟨_,δ,hδ,_,_,_,_,_,_,hV,_,_,_⟩ := hGauge
  obtain ⟨U,hU,hEq⟩ := hV
  have hSmooth := flatFacePolarTipRows_smooth H j (fun n =>
    hU n.val (mem_sphere_zero_iff_norm.mp n.property) 0 ⟨neg_lt_zero.mpr hδ,hδ⟩ 1)
  refine ⟨δ,hδ,_,hSmooth,fun r hr => ?_⟩
  have hLoc (n : Angle) := hEq (0,r) ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hr⟩ n.val
    (mem_sphere_zero_iff_norm.mp n.property)
  simp only [flatFacePolarTipRows,flatFacePolarMetricRows,readScalar,hLoc]


/-- The unweighted mixed row is (rU), so the singular derivative of
(U) has the regular continuation (Q=r^2(r(rU)'-(rU))). -/
def flatFacePolarMetricQ (M : ℝ → ℝ) (r : ℝ) : ℝ :=
  r^2 * (r * deriv M r - M r)

theorem flatFacePolarMetricQ_eq {M : ℝ → ℝ} {r : ℝ}
    (hr : r ≠ 0) (hM : DifferentiableAt ℝ M r) :
    flatFacePolarMetricQ M r = r^4 * deriv (fun s => M s/s) r := by
  have h : HasDerivAt (fun s => M s/s) ((deriv M r*r-M r*1)/r^2) r :=
    hM.hasDerivAt.div (hasDerivAt_id' r) hr
  rw [h.deriv]
  unfold flatFacePolarMetricQ
  field_simp

private theorem flatFacePolar_continuousWithinAt_tip {f g : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (h0 : f 0 = g 0) (hEq : EqOn f g (Ioo 0 δ))
    (h : ContinuousAt g 0) : ContinuousWithinAt f (Ici 0) 0 := by
  have hloc : f =ᶠ[𝓝[Ici 0] 0] g := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr hlt
    rcases eq_or_lt_of_le (show 0 ≤ r from hr) with he | hpos
    · exact he ▸ h0
    · exact hEq ⟨hpos,hlt⟩
  exact h.continuousWithinAt.congr_of_eventuallyEq hloc h0

/-- The literal projected metric rows supply the two zero tip limits
used by the flat integrated Einstein constraints. The variables are
(ell=L), (U=M/r), and (v=r(T-L)). -/
theorem flatFacePolarMetricRows_momentTips {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {D : Diamond e b (0 : Label)}
    {ξ : Four → Four} {v : Source} (hGauge : polarGauge D.q D.patch ξ v)
    (H : Harmonics) (j : ModeIndex) (a γ A : ℝ) {Y : ℝ → ℝ} (hY : ContinuousAt Y 0) :
    let W := flatFacePolarMetricRows D H j v.1
    let L (r : ℝ) := (W r).1
    let M (r : ℝ) := (W r).2.1
    let T (r : ℝ) := (W r).2.2
    let N (r : ℝ) := a/γ * (flatFacePolarMetricQ M r + r^2*L r) + A*r*Y r
    let C (r : ℝ) := r*(T r-L r) + a*r^2*(M r/r)-r*L r
    N 0 = 0 ∧ ContinuousWithinAt N (Ici 0) 0 ∧
      C 0 = 0 ∧ ContinuousWithinAt C (Ici 0) 0 := by
  intro W L M T N C
  obtain ⟨δ,hδ,Z,hZ,hEq⟩ := flatFacePolarMetricRows_tip hGauge H j
  let l (r : ℝ) := (Z r).1
  let m (r : ℝ) := (Z r).2.1
  let t (r : ℝ) := (Z r).2.2
  have hM : ContDiffAt ℝ 1 m 0 := hZ.snd.fst
  obtain ⟨d,S,hS,hD,hd⟩ := contDiffAt_one_iff.mp hM
  let d₁ (r : ℝ) := d r 1
  have hd₁ : ContinuousAt d₁ 0 :=
    ((hD 0 (mem_of_mem_nhds hS)).clm_apply continuousWithinAt_const).continuousAt hS
  let N₁ (r : ℝ) := a/γ*(r^2*(r*d₁ r-m r)+r^2*l r)+A*r*Y r
  let C₁ (r : ℝ) := r*(t r + a*m r - 2*l r)
  have hN₁ : ContinuousAt N₁ 0 :=
    (continuousAt_id.pow 2 |>.mul ((continuousAt_id.mul hd₁).sub hM.continuousAt) |>.add
      ((continuousAt_id.pow 2).mul hZ.fst.continuousAt) |>.const_mul (a/γ)).add
      ((continuousAt_id.const_mul A).mul hY)
  have hC₁ : ContinuousAt C₁ 0 :=
    continuousAt_id.mul ((hZ.snd.snd.continuousAt.add (hM.continuousAt.const_mul a)).sub
      (hZ.fst.continuousAt.const_mul 2))
  obtain ⟨ε,hε,hεS⟩ := Metric.mem_nhds_iff.mp hS
  have hsmall : 0 < min ε δ := lt_min hε hδ
  have hN0 : N 0 = 0 := by simp [N,flatFacePolarMetricQ]
  have hC0 : C 0 = 0 := by simp [C]
  refine ⟨hN0, flatFacePolar_continuousWithinAt_tip hsmall ?_ ?_ hN₁,
    hC0,flatFacePolar_continuousWithinAt_tip hsmall ?_ ?_ hC₁⟩
  · simp [hN0,N₁]
  · intro r hr
    have hI : r ∈ Ioo 0 δ := ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
    have hlt : r < ε := hr.2.trans_le (min_le_left ε δ)
    have hS' : r ∈ S := hεS (by simpa [Real.dist_eq,abs_of_pos hr.1] using hlt)
    have he : M =ᶠ[𝓝 r] m := by
      filter_upwards [isOpen_Ioo.mem_nhds hI] with s hs
      exact congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) (hEq hs).symm
    have hl : L r = l r := congrArg Prod.fst (hEq hI).symm
    have hdm : deriv m r = d₁ r := by simpa [d₁] using (hd r hS').hasDerivAt.deriv
    change a/γ*(r^2*(r*deriv M r-M r)+r^2*L r)+A*r*Y r = N₁ r
    rw [he.deriv_eq,hdm,he.eq_of_nhds,hl]
  · simp [hC0,C₁]
  · intro r hr
    have hI : r ∈ Ioo 0 δ := ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
    have he : W r = Z r := (hEq hI).symm
    change r*((W r).2.2-(W r).1) + a*r^2*((W r).2.1/r)-r*(W r).1 = C₁ r
    rw [he]
    unfold C₁ l m t
    field_simp [hr.1.ne']
    ring

end QG.Scalar.Laboratory
