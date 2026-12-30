import QG.Scalar.Measurements.Stations.Optics.StationLaunchCurl
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The compact tensor density for the launch curl, in quotient and angular coordinates. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (QuotientPoint crossMatrix oddCurl polarFrame radialMap)
open QG.Canonical.Null (Diamond tangentMix)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open private seedOddCurl_apply from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular
open private seedBondi_quotientFrame from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiChart
open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private angularSliceDeriv angularSliceDeriv_eq radialSliceDeriv radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {b : ℝ}

local instance launchDensityVolumeHaar : (volume : Measure QuotientPoint).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

private theorem launchDensity_oddCurl_smooth {Y : Function3} (hY : ContDiff ℝ ∞ Y) (i : Axis) :
    ContDiff ℝ ∞ (fun n => oddCurl Y n i) := by
  have hCross (j k : Axis) : ContDiff ℝ ∞ (fun n : Space3 => crossMatrix n j k) := by
    have hCoord (a : Axis) : ContDiff ℝ ∞ (fun n : Space3 => n a) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff
    fin_cases j <;> fin_cases k <;>
      first | exact contDiff_const | exact hCoord _ | exact (hCoord _).neg
  simp only [seedOddCurl_apply]
  exact ContDiff.sum fun k _ => (hCross i k).neg.mul
    ((hY.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

private theorem launchDensity_oddCurl_zero {Y : Function3} {n : Space3}
    (hn : n ∉ tsupport Y) (i : Axis) : oddCurl Y n i = 0 := by
  simp [seedOddCurl_apply, partialD, fderiv_of_notMem_tsupport ℝ hn]

private theorem launchDensity_chart_smooth (D : Diamond e b z) :
    ContDiffOn ℝ ∞ D.q D.patch :=
  contDiffOn_infty.mpr fun m => (D.chart.2.2.1 m).1

private def launchDensityEntry (D : Diamond e b z) (Y : Function3) (v : QuotientPoint)
    (p : FlatFaceRayPoint) (j k : Index) : ℝ :=
  ∑ i : Axis, at4 (polarFrame D.q p.1 p.2 v 0) j *
    at4 (polarFrame D.q p.1 p.2 0 (axis i)) k * oddCurl Y p.2 i

private theorem launchDensity_entry_smooth (D : Diamond e b z) {Y : Function3}
    (hY : ContDiff ℝ ∞ Y) (v : QuotientPoint) {p : FlatFaceRayPoint} (hp : p.1 ∈ D.patch)
    (j k : Index) : ContDiffAt ℝ ∞ (fun q => launchDensityEntry D Y v q j k) p := by
  have hq : ContDiffAt ℝ ∞ D.q p.1 :=
    (launchDensity_chart_smooth D).contDiffAt (D.chart.1.mem_nhds hp)
  have hD : ContDiffAt ℝ ∞ (fun q : FlatFaceRayPoint => fderiv ℝ D.q q.1 v) p :=
    ((hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).comp p contDiffAt_fst
  have hU : ContDiffAt ℝ ∞ (fun q : FlatFaceRayPoint => polarFrame D.q q.1 q.2 v 0) p := by
    apply (hD.fst.prodMk (hD.snd.smul contDiffAt_snd)).congr_of_eventuallyEq
    have hNear : ∀ᶠ q : FlatFaceRayPoint in 𝓝 p, q.1 ∈ D.patch :=
      continuous_fst.continuousAt (D.chart.1.mem_nhds hp)
    exact hNear.mono fun q hqp =>
      seedBondi_quotientFrame (((launchDensity_chart_smooth D).contDiffAt
        (D.chart.1.mem_nhds hqp)).differentiableAt (by simp)) q.2 v
  have hV (i : Axis) : ContDiffAt ℝ ∞
      (fun q : FlatFaceRayPoint => polarFrame D.q q.1 q.2 0 (axis i)) p := by
    simp only [polarFrame, map_zero, zero_add]
    exact contDiffAt_const.prodMk ((hq.snd.comp p contDiffAt_fst).smul
      (contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)))
  have hUj : ContDiffAt ℝ ∞ (fun q : FlatFaceRayPoint => at4 (polarFrame D.q q.1 q.2 v 0) j) p := by
    simpa only [Function.comp_def, coordinate_apply] using (coordinate j).contDiff.contDiffAt.comp p hU
  have hVk (i : Axis) : ContDiffAt ℝ ∞
      (fun q : FlatFaceRayPoint => at4 (polarFrame D.q q.1 q.2 0 (axis i)) k) p := by
    simpa only [Function.comp_def, coordinate_apply] using
      (coordinate k).contDiff.contDiffAt.comp p (hV i)
  exact ContDiffAt.sum fun i _ =>
    (hUj.mul (hVk i)).mul ((launchDensity_oddCurl_smooth hY i).contDiffAt.comp p contDiffAt_snd)

private theorem launchDensity_read (D : Diamond e b z) (Y : Function3) (v : QuotientPoint)
    (p : FlatFaceRayPoint) (h : Metric4) :
    (∑ j, ∑ k, launchDensityEntry D Y v p j k * h (radialMap D.q p.1 p.2) j k) =
      ∑ i, tangentMix D h p.1 p.2 v i * oddCurl Y p.2 i := by
  simp only [launchDensityEntry, tangentMix, metricPair, Finset.sum_mul]
  conv_lhs =>
    arg 2
    intro j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem launchDensity_symm_read {G : Tensor} (hG : G.IsSymm) (A : Index → Index → ℝ) :
    (∑ j, ∑ k, ((A j k + A k j) / 2) * G j k) = ∑ j, ∑ k, A j k * G j k := by
  have hSwap : (∑ j, ∑ k, A k j * G j k) = ∑ j, ∑ k, A j k * G j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by rw [hG.apply j k]
  calc
    _ = ∑ j, ∑ k, (A j k * G j k + A k j * G j k) / 2 := by
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib, hSwap]
      ring

private theorem launchDensity_integrable_mul {F G : QuotientPoint → ℝ}
    (hF : Continuous F) (hc : HasCompactSupport F)
    (hG : ∀ a ∈ tsupport F, ContinuousAt G a) :
    Integrable (fun a => F a * G a) := by
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha : a ∈ tsupport F
  · exact hF.continuousAt.mul (hG a ha)
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds ha] with p hp
    simp [image_eq_zero_of_notMem_tsupport hp]

/-- Integrating the launch curl against a test supported in the open patch
gives a smooth symmetric tensor density in the original quotient and solid-angle measures. -/
theorem stationLaunchDensity {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    {Y : Function3} (hY : ContDiff ℝ ∞ Y)
    {f : QuotientPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ D.patch) :
    ∃ J : QuotientPoint × Space3 → Tensor,
      ContDiff ℝ ∞ J ∧ tsupport J ⊆ tsupport f ×ˢ tsupport Y ∧
      (∀ a n, (J (a,n)).IsSymm) ∧
      ∀ h : Metric4,
      (∀ a ∈ tsupport f, ∀ n : Space3, ‖n‖ = 1 →
        ContDiffAt ℝ 1 h (radialMap D.q a n) ∧ (h (radialMap D.q a n)).IsSymm) →
      (∫ a, f a * stationLaunchCurl D Y h a) =
        ∫ a, ∫ n : Angle, contract (J (a,n.val)) (h (radialMap D.q a n.val)) ∂solid := by
  let u : QuotientPoint := (1,0)
  let r : QuotientPoint := (0,1)
  let df (v a : QuotientPoint) := fderiv ℝ f a v
  let w (v a : QuotientPoint) := df v a / a.2^2
  let A := launchDensityEntry D Y
  let J (p : FlatFaceRayPoint) : Tensor := Matrix.of fun j k =>
    w u p.1 * ((A r p j k + A r p k j) / 2) - w r p.1 * ((A u p j k + A u p k j) / 2)
  have hdf (v : QuotientPoint) : ContDiff ℝ ∞ (df v) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hzF {a : QuotientPoint} (ha : a ∉ tsupport f) (n : Space3) : J (a,n) = 0 := by
    ext j k
    simp [J, w, df, fderiv_of_notMem_tsupport ℝ ha]
  have hzY (a : QuotientPoint) {n : Space3} (hn : n ∉ tsupport Y) : J (a,n) = 0 := by
    ext j k
    simp [J, A, launchDensityEntry, fun i => launchDensity_oddCurl_zero hn i]
  have hJ : ContDiff ℝ ∞ J := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ D.patch
    · let E : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
        (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
      apply E.comp_contDiffAt_iff.mp
      apply contDiffAt_pi.mpr
      intro j
      apply contDiffAt_pi.mpr
      intro k
      have hA (v : QuotientPoint) (i l : Index) :
          ContDiffAt ℝ ∞ (fun q => A v q i l) p := launchDensity_entry_smooth D hY v hp i l
      have hw (v : QuotientPoint) : ContDiffAt ℝ ∞ (fun q : FlatFaceRayPoint => w v q.1) p :=
        ((hdf v).contDiffAt.comp p contDiffAt_fst).div (contDiffAt_fst.snd.pow 2)
          (pow_ne_zero 2 (D.chart.2.2.2 p.1 hp).2.1.ne')
      exact ((hw u).mul (((hA r j k).add (hA r k j)).div_const 2)).sub
        ((hw r).mul (((hA u j k).add (hA u k j)).div_const 2))
    · have hNear : ∀ᶠ q : FlatFaceRayPoint in 𝓝 p, q.1 ∉ tsupport f :=
        continuous_fst.continuousAt ((isClosed_tsupport f).isOpen_compl.mem_nhds (fun hq => hp (hs hq)))
      exact (contDiffAt_const (c := (0 : Tensor))).congr_of_eventuallyEq
        (hNear.mono fun q hq => hzF hq q.2)
  refine ⟨J, hJ, ?_, ?_, ?_⟩
  · apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport Y))
    intro p hp
    by_contra h
    rw [mem_prod, not_and_or] at h
    exact hp (h.elim (fun ha => hzF ha p.2) (hzY p.1))
  · intro a n
    ext j k
    simp [J, add_comm]
  intro h hh
  let R (v : QuotientPoint) (p : FlatFaceRayPoint) :=
    ∑ j, ∑ k, A v p j k * h (radialMap D.q p.1 p.2) j k
  let K (v : QuotientPoint) := stationLaunchMix D Y h v
  have hKdef (v a : QuotientPoint) : K v a = (∫ n : Angle, R v (a,n.val) ∂solid) / a.2^2 := by
    simp only [K, stationLaunchMix, R, A, launchDensity_read]
  have hR (v a : QuotientPoint) (ha : a ∈ tsupport f) (n : Angle) :
      ContDiffAt ℝ 1 (R v) (a,n.val) := by
    have hq : ContDiffAt ℝ 1 (fun p : FlatFaceRayPoint => D.q p.1) (a,n.val) :=
      ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds (hs ha))).comp _ contDiffAt_fst
    have hMap : ContDiffAt ℝ 1 (fun p : FlatFaceRayPoint => radialMap D.q p.1 p.2) (a,n.val) :=
      hq.fst.prodMk (hq.snd.smul contDiffAt_snd)
    have hhAt := (hh a ha n.val (mem_sphere_zero_iff_norm.mp n.property)).1
    have hPull (j k : Index) : ContDiffAt ℝ 1
        (fun p : FlatFaceRayPoint => h (radialMap D.q p.1 p.2) j k) (a,n.val) := by
      have hEntry : ContDiffAt ℝ 1 (fun p : Four => h p j k) (radialMap D.q a n.val) :=
        (contDiffAt_metric_iff.mp hhAt) j k
      simpa only [Function.comp_def] using hEntry.comp (a,n.val) hMap
    have hWeight (j k : Index) : ContDiffAt ℝ 1 (fun p => A v p j k) (a,n.val) :=
      (launchDensity_entry_smooth D hY v (p := (a,n.val)) (hs ha) j k).of_le (by simp)
    exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hWeight j k).mul (hPull j k)
  have hK (v a : QuotientPoint) (ha : a ∈ tsupport f) : ContDiffAt ℝ 1 (K v) a := by
    rw [show K v = _ from funext (hKdef v)]
    exact (seedTrace_integral_smoothAt 1 (hR v a ha)).div (contDiffAt_snd.pow 2)
      (pow_ne_zero 2 (D.chart.2.2.2 a (hs ha)).2.1.ne')
  have hVI (v s : QuotientPoint) : Integrable (fun a => df s a * K v a) :=
    launchDensity_integrable_mul (hdf s).continuous (hc.fderiv_apply ℝ s)
      (fun a ha => (hK v a (tsupport_fderiv_apply_subset ℝ s ha)).continuousAt)
  have hFI (v s : QuotientPoint) : Integrable (fun a => f a * fderiv ℝ (K v) a s) :=
    launchDensity_integrable_mul hf.continuous hc (fun a ha =>
      (((hK v a ha).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt)
  have hIBP (v s : QuotientPoint) :
      (∫ a, f a * fderiv ℝ (K v) a s) = -(∫ a, df s a * K v a) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hVI v s) (hFI v s)
      (launchDensity_integrable_mul hf.continuous hc (fun a ha => (hK v a ha).continuousAt))
      (fun a _ => hf.differentiable (by simp) a)
      (fun a ha => (hK v a ha).differentiableAt one_ne_zero)
  have hLeft (a : QuotientPoint) : f a * stationLaunchCurl D Y h a =
      f a * fderiv ℝ (K u) a r - f a * fderiv ℝ (K r) a u := by
    by_cases ha : a ∈ tsupport f
    · change f a * (radialSliceDeriv (K u) a - angularSliceDeriv (K r) a) = _
      rw [radialSliceDeriv_eq ((hK u a ha).differentiableAt one_ne_zero),
        angularSliceDeriv_eq ((hK r a ha).differentiableAt one_ne_zero), mul_sub]
    · simp [image_eq_zero_of_notMem_tsupport ha]
  have hRight (a : QuotientPoint) :
      (∫ n : Angle, contract (J (a,n.val)) (h (radialMap D.q a n.val)) ∂solid) =
        df u a * K r a - df r a * K u a := by
    by_cases ha : a ∈ tsupport f
    · have hPair (n : Angle) :
          contract (J (a,n.val)) (h (radialMap D.q a n.val)) =
            w u a * R r (a,n.val) - w r a * R u (a,n.val) := by
        have hSym := (hh a ha n.val (mem_sphere_zero_iff_norm.mp n.property)).2
        simp only [contract, J, Matrix.of_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib,
          ← Finset.mul_sum, launchDensity_symm_read hSym, R]
      have hInt (v : QuotientPoint) : Integrable (fun n : Angle => R v (a,n.val)) solid :=
        flatFace_integrableSphere_of_continuousAt fun n =>
          (hR v a ha n).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
      rw [integral_congr_ae (.of_forall hPair),
        integral_sub ((hInt r).const_mul _) ((hInt u).const_mul _),
        integral_const_mul, integral_const_mul, hKdef, hKdef]
      simp only [w]
      ring
    · simp [hzF ha, df, fderiv_of_notMem_tsupport ℝ ha, contract]
  simp_rw [hLeft, hRight]
  rw [integral_sub (hFI u r) (hFI r u), integral_sub (hVI r u) (hVI u r), hIBP, hIBP]
  ring

end QG.Scalar.Measurements.Stations
