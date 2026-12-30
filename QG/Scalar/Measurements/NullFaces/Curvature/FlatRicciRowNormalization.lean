import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciProjectedConstraints

/-! Identification of the radial derivatives with the literal metric reads. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceClockVector flatFaceRadialVector flatFaceUnitAngular
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private facePolar_sphereHessContDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension
open Matrix

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem flatRicci_metricPair_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : E} {k : ℕ∞ω} {V : E → Tensor} {v w : E → Four}
    (hV : ∀ i j, ContDiffAt ℝ k (fun z => V z i j) p)
    (hv : ContDiffAt ℝ k v p) (hw : ContDiffAt ℝ k w p) :
    ContDiffAt ℝ k (fun z => metricPair (V z) (v z) (w z)) p := by
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  simpa only [Function.comp_def,QG.Scalar.Geometry.Gauge.coordinate_apply] using
    ((hV i j).mul ((QG.Scalar.Geometry.Gauge.coordinate i).contDiff.contDiffAt.comp p hv)).mul
      ((QG.Scalar.Geometry.Gauge.coordinate j).contDiff.contDiffAt.comp p hw)

section

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ}
variable (D : QG.Canonical.Null.Diamond e b (0 : Label)) (v : Metric4)

/-- Negative lapse entry, with the physical radial vector. -/
def flatRicciLapse (p : QuotientPoint × Space3) : ℝ :=
  -metricPair (v (radialMap D.q p.1 p.2)) flatFaceClockVector (flatFaceRadialVector p.2)

/-- Negative clock entry, with both legs in the physical clock direction. -/
def flatRicciClock (p : QuotientPoint × Space3) : ℝ :=
  -metricPair (v (radialMap D.q p.1 p.2)) flatFaceClockVector flatFaceClockVector

/-- Negative mixed entry, with a unit-radius angular leg. -/
def flatRicciShift (i : Axis) (p : QuotientPoint × Space3) : ℝ :=
  -metricPair (v (radialMap D.q p.1 p.2)) flatFaceClockVector (flatFaceUnitAngular p.2 i)

private theorem flatRicci_row_contDiffAt {p : QuotientPoint × Space3}
    (hp : p.1 ∈ D.patch) {k : ℕ} (hv : ContDiffAt ℝ k v (radialMap D.q p.1 p.2)) :
    ContDiffAt ℝ k (flatRicciLapse D v) p ∧ ContDiffAt ℝ k (flatRicciClock D v) p ∧
      ∀ i, ContDiffAt ℝ k (flatRicciShift D v i) p := by
  have hq := ((D.chart.2.2.1 k).1.contDiffAt (D.chart.1.mem_nhds hp)).comp p contDiffAt_fst
  have hmap : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => radialMap D.q z.1 z.2) p :=
    hq.fst.prodMk (hq.snd.smul contDiffAt_snd)
  have hEntry (i j : Index) :
      ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => v (radialMap D.q z.1 z.2) i j) p := by
    have he : ContDiffAt ℝ k (fun z : Four => v z i j) (radialMap D.q p.1 p.2) :=
      QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp hv i j
    exact he.comp p hmap
  have hRad : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => flatFaceRadialVector z.2) p :=
    contDiffAt_const.prodMk contDiffAt_snd
  have hUnit (i : Axis) :
      ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => flatFaceUnitAngular z.2 i) p :=
    contDiffAt_const.prodMk
      (contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd))
  exact ⟨(flatRicci_metricPair_contDiffAt hEntry contDiffAt_const hRad).neg,
    (flatRicci_metricPair_contDiffAt hEntry contDiffAt_const contDiffAt_const).neg,
    fun i => (flatRicci_metricPair_contDiffAt hEntry contDiffAt_const (hUnit i)).neg⟩

end

private theorem flatRicci_cutDerivative_angularProduct
    {f : QuotientPoint × Space3 → ℝ} {g : Space3 → ℝ} {p : QuotientPoint × Space3}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p.2) :
    flatRicciCutDerivative (fun q => f q * g q.2) p = flatRicciCutDerivative f p * g p.2 := by
  let J := (ContinuousLinearMap.snd ℝ QuotientPoint Space3)
  have hG := hg.hasFDerivAt.comp p J.hasFDerivAt
  have h := (hf.hasFDerivAt.mul hG).fderiv
  change fderiv ℝ (fun q : QuotientPoint × Space3 => f q * g q.2) p = _ at h
  rw [flatRicciCutDerivative,h,flatRicciCutDerivative]
  simp [J,mul_comm]

private theorem flatRicci_cutDerivative_angularSum
    {f : Axis → QuotientPoint × Space3 → ℝ} {g : Axis → Space3 → ℝ}
    {p : QuotientPoint × Space3} (hf : ∀ i, DifferentiableAt ℝ (f i) p)
    (hg : ∀ i, DifferentiableAt ℝ (g i) p.2) :
    flatRicciCutDerivative (fun q => ∑ i : Axis, f i q * g i q.2) p =
      ∑ i : Axis, flatRicciCutDerivative (f i) p * g i p.2 := by
  let F (i : Axis) (q : QuotientPoint × Space3) := f i q * g i q.2
  have hF (i : Axis) : DifferentiableAt ℝ (F i) p := (hf i).mul ((hg i).comp p differentiableAt_snd)
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hF i).hasFDerivAt).fderiv
  change flatRicciCutDerivative (fun q => ∑ i : Axis, F i q) p = _
  rw [flatRicciCutDerivative,h,_root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => flatRicci_cutDerivative_angularProduct (hf i) (hg i)

/-- The two scalar derivatives of the mixed read are the first and second
solid-angle integrals of the physically normalized shift derivatives. -/
theorem flatRicci_literalShift_derivatives {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Metric4) (H : Harmonics) (j : ModeIndex) {r : ℝ} (hp : (0,r) ∈ D.patch)
    (hv : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ContDiffAt ℝ 2 v (radialMap D.q (0,s) n.val)) :
    let M (s : ℝ) := (flatFacePolarMetricRows D H j v s).2.1
    let g (i : Axis) (n : Space3) := sphereGradient (H.atMode j) n i
    let m := flatRicciShift D v
    let m₁ (i : Axis) := flatRicciCutDerivative (m i)
    let m₂ (i : Axis) := flatRicciCutDerivative (m₁ i)
    HasDerivAt M ((∫ n : Angle, ∑ i : Axis, m₁ i ((0,r),n.val) * g i n.val ∂solid) / angular j) r ∧
    HasDerivAt (deriv M) ((∫ n : Angle, ∑ i : Axis, m₂ i ((0,r),n.val) * g i n.val ∂solid) / angular j) r := by
  intro M g m m₁ m₂
  let F (p : QuotientPoint × Space3) := ∑ i : Axis, m i p * g i p.2
  have hg (n : Angle) (i : Axis) : ContDiffAt ℝ 2 (g i) n.val := by
    have hn : n.val ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
    exact (sphereGradient_component_smooth (H.smooth j.degree j.component 4) i hn).of_le (by norm_num)
  have hPart : ∀ᶠ s : ℝ in 𝓝 r, (0,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)
  have hF : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ContDiffAt ℝ 2 F ((0,s),n.val) := by
    filter_upwards [hPart,hv] with s hs hvs n
    exact ContDiffAt.sum fun i _ =>
      ((flatRicci_row_contDiffAt D v hs (hvs n)).2.2 i).mul ((hg n i).comp ((0,s),n.val) contDiffAt_snd)
  have hM : M = fun s => (∫ n : Angle, F ((0,s),n.val) ∂solid)/angular j := by
    funext s
    change -(∫ n : Angle, ∑ i : Axis, _ ∂solid)/angular j = _
    rw [← integral_neg]
    refine congrArg (· / angular j) (integral_congr_ae (.of_forall fun n => ?_))
    simp only [F,m,flatRicciShift,neg_mul,Finset.sum_neg_distrib]
    rfl
  have h₁ (n : Angle) :
      flatRicciCutDerivative F ((0,r),n.val) = ∑ i : Axis, m₁ i ((0,r),n.val)*g i n.val :=
    flatRicci_cutDerivative_angularSum
      (fun i => ((flatRicci_row_contDiffAt D v hp (hv.self_of_nhds n)).2.2 i).differentiableAt two_ne_zero)
      (fun i => (hg n i).differentiableAt two_ne_zero)
  rw [hM]
  constructor
  · have h := (flatRicciCut_integral_hasDerivAt (fun n => (hF.self_of_nhds n).of_le
      (by decide))).div_const (angular j)
    rwa [integral_congr_ae (.of_forall h₁)] at h
  · have h := (flatRicciCut_integral_hasDerivAt_deriv hF).div_const (angular j)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hF] with s hs
      have hh := flatRicciCut_integral_hasDerivAt (fun n => (hs n).of_le (by decide))
      rw [hh.deriv]
      exact (hh.div_const (angular j)).deriv
    · -- Differentiate the pointwise angular product formula on a joint germ.
      refine congrArg (· / angular j) (integral_congr_ae (.of_forall fun n => ?_))
      let p : QuotientPoint × Space3 := ((0,r),n.val)
      let G (q : QuotientPoint × Space3) := ∑ i : Axis, m₁ i q * g i q.2
      have hm (i : Axis) : ContDiffAt ℝ 2 (m i) p :=
        (flatRicci_row_contDiffAt D v hp (hv.self_of_nhds n)).2.2 i
      have he : flatRicciCutDerivative F =ᶠ[𝓝 p] G := by
        have hm' : ∀ᶠ q in 𝓝 p, ∀ i, DifferentiableAt ℝ (m i) q := by
          exact Filter.eventually_all.mpr fun i =>
            (hm i).eventually (by simp) |>.mono
              fun q hq => hq.differentiableAt two_ne_zero
        have hg' : ∀ᶠ q in 𝓝 p, ∀ i, DifferentiableAt ℝ (g i) q.2 := by
          exact Filter.eventually_all.mpr fun i =>
            continuous_snd.continuousAt.tendsto.eventually
              ((hg n i).eventually (by simp) |>.mono fun q hq => hq.differentiableAt two_ne_zero)
        filter_upwards [hm',hg'] with q hmq hgq
        exact flatRicci_cutDerivative_angularSum hmq hgq
      change flatRicciCutDerivative (flatRicciCutDerivative F) p = _
      have hD : flatRicciCutDerivative (flatRicciCutDerivative F) p = flatRicciCutDerivative G p :=
        congrArg (fun L : (QuotientPoint × Space3) →L[ℝ] ℝ => L ((0,1),0)) (he.fderiv_eq (𝕜 := ℝ))
      rw [hD]
      exact flatRicci_cutDerivative_angularSum
        (fun i => (((hm i).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).differentiableAt one_ne_zero)
        (fun i => (hg n i).differentiableAt two_ne_zero)

/-- The scalar integrand for the physical clock entry has the literal
unweighted harmonic read as its radial primitive. -/
theorem flatRicci_literalClock_derivative {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Metric4) (H : Harmonics) (j : ModeIndex) {r : ℝ} (hp : (0,r) ∈ D.patch)
    (hv : ∀ n : Angle, ContDiffAt ℝ 1 v (radialMap D.q (0,r) n.val)) :
    HasDerivAt (fun s => (flatFacePolarMetricRows D H j v s).2.2)
      (readScalar H j (fun n => flatRicciCutDerivative (flatRicciClock D v) ((0,r),n))) r := by
  let F (q : QuotientPoint × Space3) := flatRicciClock D v q * H.atMode j q.2
  have hF (n : Angle) : ContDiffAt ℝ 1 F ((0,r),n.val) :=
    (flatRicci_row_contDiffAt D v hp (hv n)).2.1.mul
      ((H.smooth j.degree j.component 1).contDiffAt.comp ((0,r),n.val) contDiffAt_snd)
  have he (n : Angle) : flatRicciCutDerivative F ((0,r),n.val) =
      flatRicciCutDerivative (flatRicciClock D v) ((0,r),n.val) * H.atMode j n.val :=
    flatRicci_cutDerivative_angularProduct
      ((flatRicci_row_contDiffAt D v hp (hv n)).2.1.differentiableAt one_ne_zero)
      ((H.smooth j.degree j.component 1).differentiable one_ne_zero n.val)
  have h := flatRicciCut_integral_hasDerivAt hF
  rw [integral_congr_ae (.of_forall he)] at h
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  change _ = (∫ n : Angle, F ((0,s),n.val) ∂solid)
  simp only [flatFacePolarMetricRows,readScalar,F,flatRicciClock,neg_mul,integral_neg]

/-- The radial derivative of the normalized-block projection is the projection of
the radial derivative of its tensor entries. -/
theorem flatRicci_block_derivative_read {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Source) (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree) {r : ℝ}
    (hr : r ≠ 0) (hp : (0,r) ∈ D.patch)
    (hv : ∀ n : Angle, ContDiffAt ℝ 1 v.1 (radialMap D.q (0,r) n.val))
    (hB : ∀ (n : Angle) (i k : Axis), DifferentiableAt ℝ
      (fun q => flatRicciNormalizedBlock D v.1 q i k) ((0,r),n.val)) :
    let a := angular j
    let X (s : ℝ) := QG.Canonical.Null.rawEven D H v j s 0/(polarA c a*s)
    HasDerivAt (fun s => a*(a-2)*X s)
      (∫ n : Angle, dot3 (Matrix.of fun i k =>
        flatRicciCutDerivative (fun q => flatRicciNormalizedBlock D v.1 q i k) ((0,r),n.val))
          (sphereHess (H.atMode j) n.val) ∂solid) r := by
  intro a X
  let W (p : QuotientPoint × Space3) :=
    dot3 (flatRicciNormalizedBlock D v.1 p) (sphereHess (H.atMode j) p.2)
  have h := flatRicci_normalizedBlock_integral_hasDerivAt D v.1 H j hr hp hv
  change HasDerivAt (fun s => ∫ n : Angle, W ((0,s),n.val) ∂solid)
    (∫ n : Angle, flatRicciCutDerivative W ((0,r),n.val) ∂solid) r at h
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    exact (flatRicci_normalizedBlock_read D v H j hj hs).symm
  · apply integral_congr_ae
    refine .of_forall fun n => ?_
    have hn : n.val ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
    let p : QuotientPoint × Space3 := ((0,r),n.val)
    let f (i k : Axis) (q : QuotientPoint × Space3) := flatRicciNormalizedBlock D v.1 q i k
    let g (i k : Axis) (y : Space3) := sphereHess (H.atMode j) y i k
    have hg (i k : Axis) : DifferentiableAt ℝ (g i k) n.val :=
      (facePolar_sphereHessContDiffAt H j hn i k).differentiableAt one_ne_zero
    change flatRicciCutDerivative (fun q => ∑ i : Axis, ∑ k : Axis, f i k q * g i k q.2) p =
      ∑ i : Axis, ∑ k : Axis, flatRicciCutDerivative (f i k) p * g i k p.2
    have hSum (i : Axis) : DifferentiableAt ℝ (fun q => ∑ k : Axis, f i k q * g i k q.2) p :=
      DifferentiableAt.fun_sum fun k (_ : k ∈ Finset.univ) => by
        have hfg : DifferentiableAt ℝ (fun q : QuotientPoint × Space3 => g i k q.2) p :=
          (hg i k).comp p (f := Prod.snd) (g := g i k) differentiableAt_snd
        exact (hB n i k).mul hfg
    have hOuter := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hSum i).hasFDerivAt).fderiv
    rw [flatRicciCutDerivative,hOuter,_root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => flatRicci_cutDerivative_angularSum (hB n i) (hg i)

end QG.Scalar.Laboratory
