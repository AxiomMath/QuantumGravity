import QG.Scalar.Measurements.Stations.Optics.StationLaunchCurl
import QG.Scalar.Measurements.Stations.AngularModes.StationOddGram
import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularCurl

/-! The odd harmonic expansion of the physical launch curl at a point of the open patch. -/

noncomputable section

open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (QuotientPoint ModeIndex Species angular crossMatrix oddCurl polarFrame radialMap
  readScalar)
open QG.Canonical.Null (Diamond tangentMix)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open private launchOddCurl_smooth from QG.Scalar.Measurements.Stations.Optics.StationLaunchCurl
open private seedOddCurl_apply from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular
open private seedBondi_quotientFrame from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiChart
open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private flatRicci_metricPair_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private crossMatrix_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private angular_curl_adjoint from QG.Scalar.Measurements.NullFaces.Flux.FaceAngularCurl
open private angularSliceDeriv angularSliceDeriv_eq radialSliceDeriv radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {b : ℝ}

local instance launchParsevalFiniteSolid : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

private def launchParseval_row (D : Diamond e b z) (h : Metric4) (v : QuotientPoint)
    (i : Axis) (p : FlatFaceRayPoint) : ℝ :=
  tangentMix D h p.1 p.2 v i / p.1.2^2

private theorem launchParseval_row_smooth (D : Diamond e b z) {h : Metric4}
    {p : FlatFaceRayPoint} (hp : p.1 ∈ D.patch)
    (hh : ContDiffAt ℝ 2 h (radialMap D.q p.1 p.2)) (v : QuotientPoint) (i : Axis) :
    ContDiffAt ℝ 2 (launchParseval_row D h v i) p := by
  have hqNat (n : ℕ) : ContDiffOn ℝ n D.q D.patch := (D.chart.2.2.1 n).1
  have hq (n : ℕ) : ContDiffAt ℝ n D.q p.1 := (hqNat n).contDiffAt (D.chart.1.mem_nhds hp)
  have hq' : ContDiffAt ℝ 2 (fun q : FlatFaceRayPoint => D.q q.1) p :=
    (hq 2).comp p contDiffAt_fst
  have hMap : ContDiffAt ℝ 2 (fun q : FlatFaceRayPoint => radialMap D.q q.1 q.2) p :=
    hq'.fst.prodMk (hq'.snd.smul contDiffAt_snd)
  have hE (j k : Index) : ContDiffAt ℝ 2 (fun q : FlatFaceRayPoint =>
      h (radialMap D.q q.1 q.2) j k) p := by
    simpa only [Function.comp_def] using ((contDiffAt_metric_iff.mp hh) j k).comp p hMap
  have hd : ContDiffAt ℝ 2 (fun q : FlatFaceRayPoint => fderiv ℝ D.q q.1 v) p :=
    (((hq 3).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).comp p contDiffAt_fst
  have hU : ContDiffAt ℝ 2 (fun q : FlatFaceRayPoint => polarFrame D.q q.1 q.2 v 0) p := by
    apply (hd.fst.prodMk (hd.snd.smul contDiffAt_snd)).congr_of_eventuallyEq
    have hNear : ∀ᶠ q : FlatFaceRayPoint in 𝓝 p, q.1 ∈ D.patch :=
      continuous_fst.continuousAt (D.chart.1.mem_nhds hp)
    exact hNear.mono fun q hqp =>
      seedBondi_quotientFrame (((hqNat 1).contDiffAt
        (D.chart.1.mem_nhds hqp)).differentiableAt one_ne_zero) q.2 v
  have hV : ContDiffAt ℝ 2
      (fun q : FlatFaceRayPoint => polarFrame D.q q.1 q.2 0 (axis i)) p := by
    simp only [polarFrame, map_zero, zero_add]
    exact contDiffAt_const.prodMk (hq'.snd.smul
      (contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)))
  exact (flatRicci_metricPair_contDiffAt hE hU hV).div (contDiffAt_fst.snd.pow 2)
    (pow_ne_zero 2 (D.chart.2.2.2 p.1 hp).2.1.ne')

private def launchParseval_rowDeriv (D : Diamond e b z) (h : Metric4) (v s : QuotientPoint)
    (a : QuotientPoint) (n : Space3) (i : Axis) : ℝ :=
  fderiv ℝ (launchParseval_row D h v i) (a,n) (s,0)

private theorem launchParseval_rowDeriv_smooth (D : Diamond e b z) {h : Metric4}
    {a : QuotientPoint} (ha : a ∈ D.patch) {n : Space3}
    (hh : ContDiffAt ℝ 2 h (radialMap D.q a n)) (v s : QuotientPoint) (i : Axis) :
    ContDiffAt ℝ 1 (fun y => launchParseval_rowDeriv D h v s a y i) n :=
  (((launchParseval_row_smooth D (p := (a,n)) ha hh v i).fderiv_right (m := 1)
    (by norm_num)).clm_apply
      (contDiffAt_const (c := ((s,0) : FlatFaceRayPoint)))).comp n
        (contDiffAt_const.prodMk contDiffAt_id)

private theorem launchParseval_mix_diff (D : Diamond e b z) {a : QuotientPoint}
    (ha : a ∈ D.patch) {h : Metric4}
    (hh : ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 h (radialMap D.q a n))
    {Y : Function3} (hY : ContDiff ℝ ∞ Y) (v : QuotientPoint) :
    ContDiffAt ℝ 1 (stationLaunchMix D Y h v) a ∧
      ∀ s : QuotientPoint, fderiv ℝ (stationLaunchMix D Y h v) a s =
        ∫ n : Angle, ∑ i, launchParseval_rowDeriv D h v s a n.val i * oddCurl Y n.val i ∂solid := by
  let R := launchParseval_row D h v
  let W (i : Axis) (p : FlatFaceRayPoint) := oddCurl Y p.2 i
  let E (p : FlatFaceRayPoint) := ∑ i, R i p * W i p
  have hEq : stationLaunchMix D Y h v = fun q => ∫ n : Angle, E (q,n.val) ∂solid := by
    funext q
    unfold stationLaunchMix
    rw [← integral_div]
    apply integral_congr_ae
    exact .of_forall fun n => by
      change (∑ i : Axis, tangentMix D h q n.val v i * oddCurl Y n.val i) / q.2^2 =
        E (q,n.val)
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [E,R,W,launchParseval_row]
        ring
  have hR (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (R i) (a,n.val) :=
    (launchParseval_row_smooth D (p := (a,n.val)) ha
      (hh n.val (mem_sphere_zero_iff_norm.mp n.property)) v i).of_le (by simp)
  have hW (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (W i) (a,n.val) :=
    (((launchOddCurl_smooth hY i).of_le (by simp)).contDiffAt).comp (a,n.val) contDiffAt_snd
  have hE (n : Angle) : ContDiffAt ℝ 1 E (a,n.val) :=
    ContDiffAt.sum fun i _ => (hR n i).mul (hW n i)
  rw [hEq]
  refine ⟨seedTrace_integral_smoothAt 1 hE, fun s => ?_⟩
  rw [seedPolarLie_integral_fderiv hE]
  apply integral_congr_ae
  exact .of_forall fun n => by
    have hDW (i : Axis) : fderiv ℝ (W i) (a,n.val) (s,0) = 0 := by
      change fderiv ℝ ((fun y => oddCurl Y y i) ∘ Prod.snd) (a,n.val) (s,0) = 0
      rw [fderiv_comp (a,n.val) ((launchOddCurl_smooth hY i).differentiable two_ne_zero n.val)
        differentiableAt_snd, ContinuousLinearMap.comp_apply, fderiv_snd]
      exact map_zero _
    change fderiv ℝ (fun p => ∑ i, R i p * W i p) (a,n.val) (s,0) = _
    rw [fderiv_fun_sum (fun i _ => (hR n i).differentiableAt_one.fun_mul (hW n i).differentiableAt_one),
      _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [fderiv_fun_mul (hR n i).differentiableAt_one (hW n i).differentiableAt_one,
        _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hDW, smul_zero, zero_add, smul_eq_mul]
      exact mul_comm _ _

private def launchParseval_angularField (D : Diamond e b z) (h : Metric4)
    (a : QuotientPoint) (n : Space3) (i : Axis) : ℝ :=
  launchParseval_rowDeriv D h (1,0) (0,1) a n i - launchParseval_rowDeriv D h (0,1) (1,0) a n i

private theorem launchParseval_curl_integral (D : Diamond e b z) {a : QuotientPoint}
    (ha : a ∈ D.patch) {h : Metric4}
    (hh : ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 h (radialMap D.q a n))
    {Y : Function3} (hY : ContDiff ℝ ∞ Y) :
    stationLaunchCurl D Y h a =
      ∫ n : Angle, ∑ i, launchParseval_angularField D h a n.val i * oddCurl Y n.val i ∂solid := by
  have hU := launchParseval_mix_diff D ha hh hY (1,0)
  have hR := launchParseval_mix_diff D ha hh hY (0,1)
  have hInt (v s : QuotientPoint) : Integrable
      (fun n : Angle => ∑ i, launchParseval_rowDeriv D h v s a n.val i * oddCurl Y n.val i)
      solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n =>
      (launchParseval_rowDeriv_smooth D ha (hh n.val (mem_sphere_zero_iff_norm.mp n.property))
        v s i).continuousAt.mul (launchOddCurl_smooth hY i).continuous.continuousAt
  change radialSliceDeriv (stationLaunchMix D Y h (1,0)) a -
      angularSliceDeriv (stationLaunchMix D Y h (0,1)) a = _
  rw [radialSliceDeriv_eq (hU.1.differentiableAt one_ne_zero),
    angularSliceDeriv_eq (hR.1.differentiableAt one_ne_zero), hU.2, hR.2,
    ← integral_sub (hInt (1,0) (0,1)) (hInt (0,1) (1,0))]
  exact integral_congr_ae (.of_forall fun n => by
    simp only [launchParseval_angularField, sub_mul, Finset.sum_sub_distrib])

private theorem launchParseval_angular_density (D : Diamond e b z) {a : QuotientPoint}
    (ha : a ∈ D.patch) {h : Metric4}
    (hh : ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 h (radialMap D.q a n)) :
    ∃ F : C(Angle, ℝ), ∀ Y : Function3, ContDiff ℝ ∞ Y →
      stationLaunchCurl D Y h a = ∫ n : Angle, F n * Y n.val ∂solid := by
  let Z := launchParseval_angularField D h a
  let V (j : Axis) (n : Space3) := ∑ i, Z n i * crossMatrix n i j
  have hZ (i : Axis) (n : Angle) : ContDiffAt ℝ 1 (fun y => Z y i) n.val := by
    have hAt := hh n.val (mem_sphere_zero_iff_norm.mp n.property)
    exact (launchParseval_rowDeriv_smooth D ha hAt (1,0) (0,1) i).sub
      (launchParseval_rowDeriv_smooth D ha hAt (0,1) (1,0) i)
  obtain ⟨U,hU,hSphere,hV⟩ := faceAngular_neighbourhood (v := V) 1 fun j n =>
    ContDiffAt.sum fun i _ => (hZ i n).mul
      (((crossMatrix_smooth i j).of_le (by norm_num)).contDiffAt)
  have hDiv (n : Angle) : ContinuousAt (flatFaceSphereDiv V) n.val :=
    ((flatFaceSphereDiv_smoothOn hU (k := 0) hV).contDiffAt
      (hU.mem_nhds (hSphere n.property))).continuousAt
  refine ⟨⟨fun n => flatFaceSphereDiv V n.val, continuous_iff_continuousAt.mpr fun n =>
    (hDiv n).comp (f := Subtype.val) continuous_subtype_val.continuousAt⟩, fun Y hY => ?_⟩
  rw [launchParseval_curl_integral D ha hh hY]
  change _ = ∫ n : Angle, flatFaceSphereDiv V n.val * Y n.val ∂solid
  rw [flatFaceSphereDiv_adjoint hU hSphere hV (hY.of_le (by simp)).contDiffOn, ← integral_neg]
  exact integral_congr_ae (.of_forall fun n => (angular_curl_adjoint n (Z n.val) Y).symm)

private theorem launchParseval_constant (D : Diamond e b z) (h : Metric4) (a : QuotientPoint)
    (k : ℝ) : stationLaunchCurl D (fun _ => k) h a = 0 := by
  have hZero (n : Space3) (i : Axis) : oddCurl (fun _ => k) n i = 0 := by
    simp [seedOddCurl_apply, partialD]
  simp [stationLaunchCurl, stationLaunchMix, hZero]

/-- The scalar harmonic expansion of the angular density gives the odd
column pairing at a patch point where the dipole curl vanishes. -/
theorem stationLaunchParseval {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    {a : QuotientPoint} (ha : a ∈ D.patch)
    {h : Metric4} (hh : ∀ n : Space3, ‖n‖ = 1 →
      ContDiffAt ℝ ∞ h (radialMap D.q a n))
    (hdip : ∀ j, stationLaunchCurl D (Barriers.modes.Y 1 j) h a = 0)
    {Y : Function3} (hY : ContDiff ℝ ∞ Y) :
    HasSum (fun m => stationOddColumn Barriers.modes Y m * stationProbeCurl D Barriers.modes m h a)
      (a.2^3 / Real.sqrt (c.gamma*c.hbar) * stationLaunchCurl D Y h a / D.k a) := by
  obtain ⟨F, hF⟩ := launchParseval_angular_density D ha
    (fun n hn => (hh n hn).of_le (by simp))
  let T : C(Angle, ℝ) := ⟨fun n => Y n.val, hY.continuous.comp continuous_subtype_val⟩
  let f := ContinuousMap.toLp 2 solid ℝ T
  let g := ContinuousMap.toLp 2 solid ℝ F
  have hYcoeff (j : SolidHarmonicIndex) :
      ⟪f,solidHarmonicHilbertBasis j⟫_ℝ = solidCoefficient Y j := by
    rw [solidHarmonicHilbertBasis_apply]
    exact solid_inner_toLp _ _
  have hCurlcoeff (j : SolidHarmonicIndex) :
      ⟪solidHarmonicHilbertBasis j,g⟫_ℝ = stationLaunchCurl D (Barriers.modes.Y j.1 j.2) h a := by
    rw [real_inner_comm, solidHarmonicHilbertBasis_apply]
    exact (solid_inner_toLp _ _).trans (hF _ (contDiff_infty.mpr (Barriers.modes.smooth j.1 j.2))).symm
  have hIntegral : ⟪f,g⟫_ℝ = stationLaunchCurl D Y h a := by
    rw [real_inner_comm]
    exact (solid_inner_toLp _ _).trans (hF Y hY).symm
  let A (j : SolidHarmonicIndex) :=
    solidCoefficient Y j * stationLaunchCurl D (Barriers.modes.Y j.1 j.2) h a
  have hA : HasSum A (stationLaunchCurl D Y h a) := by
    simpa only [A, hYcoeff, hCurlcoeff, hIntegral] using
      solidHarmonicHilbertBasis.hasSum_inner_mul_inner f g
  let I (j : {m : ModeIndex // m.type = .odd}) : SolidHarmonicIndex :=
    ⟨j.val.degree, j.val.component⟩
  have hI : Injective I := by
    rintro ⟨⟨s,d,j,hs⟩,ho⟩ ⟨⟨s',d',j',hs'⟩,ho'⟩ he
    change s = Species.odd at ho
    change s' = Species.odd at ho'
    subst s
    subst s'
    change (⟨d,j⟩ : SolidHarmonicIndex) = ⟨d',j'⟩ at he
    cases he
    rfl
  have hLow (j : SolidHarmonicIndex) (hj : j ∉ range I) : A j = 0 := by
    have hd : j.1 < 2 := by
      by_contra hd
      exact hj ⟨⟨⟨.odd,j.1,j.2,fun _ => Nat.le_of_not_gt hd⟩,rfl⟩, by cases j; rfl⟩
    obtain ⟨d,k⟩ := j
    have hD : d = 0 ∨ d = 1 := by dsimp at hd; omega
    rcases hD with rfl | rfl
    · have hConst : Barriers.modes.Y 0 k = fun _ => Barriers.modes.Y 0 k 0 := by
        funext n
        simpa only [zero_smul, pow_zero, one_mul] using (Barriers.modes.homogeneous 0 k 0 n).symm
      change solidCoefficient Y (⟨0,k⟩ : SolidHarmonicIndex) *
        stationLaunchCurl D (Barriers.modes.Y 0 k) h a = 0
      rw [hConst, launchParseval_constant, mul_zero]
    · exact mul_eq_zero_of_right _ (hdip k)
  have hOther (m : ModeIndex)
      (hm : m ∉ range (Subtype.val : {m : ModeIndex // m.type = .odd} → ModeIndex)) :
      stationOddColumn Barriers.modes Y m * stationProbeCurl D Barriers.modes m h a = 0 := by
    have hmo : m.type ≠ .odd := fun ho => hm ⟨⟨m,ho⟩,rfl⟩
    simp [stationOddColumn, hmo]
  apply (Subtype.val_injective.hasSum_iff hOther).mp
  let C := a.2^3 / Real.sqrt (c.gamma*c.hbar) / D.k a
  have hScaled := ((hI.hasSum_iff hLow).mpr hA).mul_left C
  have hResult : C * stationLaunchCurl D Y h a =
      a.2^3 / Real.sqrt (c.gamma*c.hbar) * stationLaunchCurl D Y h a / D.k a := by
    dsimp only [C]
    ring
  rw [hResult] at hScaled
  refine hScaled.congr_fun fun j => ?_
  have hn := stationLaunchCurl_odd D Barriers.modes j.val j.property h a
  have hCoeff : solidCoefficient Y (I j) = readScalar Barriers.modes j.val Y := rfl
  symm
  change C * A (I j) =
    stationOddColumn Barriers.modes Y j.val * stationProbeCurl D Barriers.modes j.val h a
  calc
    _ = solidCoefficient Y (I j) *
        (a.2^3 / Real.sqrt (c.gamma*c.hbar) *
          stationLaunchCurl D (Barriers.modes.atMode j.val) h a / D.k a) := by
      dsimp only [A,C,I,ScalarModel.Null.Harmonics.atMode]
      ring
    _ = _ := by rw [← hn, hCoeff, stationOddColumn, ite_eq_left j.property, mul_assoc]

end QG.Scalar.Measurements.Stations
