import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarVectorCalc
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockSphere

/-! The vector part of the marked vacuum Komar rim, integrated to the vertex. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (completeIn tangentBlock tangentMix)
open QG.Scalar.Barriers QG.Scalar.Fields
open scoped ContDiff InnerProductSpace Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatKomarVector_partial_zero flatKomarVector_weightedDerivative flatKomarVector_radial
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarVectorCalc
open private flatFaceClockVector flatFaceUnitAngular from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
open private flatFaceMetricPair_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove
open private entry from QG.Scalar.Geometry.Spacetime.MetricDifferential
open private flatRicci_row_contDiffAt flatRicci_metricPair_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private flatRicci_cutDerivative_hasDerivAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup

set_option autoImplicit false
set_option maxHeartbeats 5000000

private theorem flatKomarVector_unitAngular_smooth {p : FlatFaceRayPoint} (k : ℕ) (i : Axis) :
    ContDiffAt ℝ k (fun q : FlatFaceRayPoint => flatFaceUnitAngular q.2 i) p :=
  contDiffAt_const.prodMk
    (contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd))

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
  {χ : Test} {shape : ℝ}

/-- The mixed vacuum constraint and the TT sphere adjoint give the rim
vector term as a radial moment of the normalized angular block. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarVector
    (P : SeedDiamondRawInputs e (0 : Label) τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
      let u := movePoints D.g D.field (Au-Ru) U.ξ
      let v := movePoints D.g D.field (Av-Rv) V.ξ
      let X := P.polarLieCoordinate U.ξ
      let R := D.rim
      (∀ r ∈ Ioc 0 R, ∀ n : Space3, ‖n‖ = 1 → flatRicciLapse D v.1 ((0,r),n) = 0) →
      let Q (r : ℝ) (i : Axis) (n : Space3) := r^2 *
        (flatRicciCutDerivative (seedSphereShift D v.1 i) ((0,r),n) -
          2 * seedSphereShift D v.1 i ((0,r),n) / r)
      let C (r : ℝ) := ∫ n : Angle, dot3 (flatRicciNormalizedBlock D v.1 ((0,r),n.val))
        (tangentBlock D u.1 (0,R) n.val) ∂solid
      (∫ n : Angle, ∑ i : Axis, Q R i n.val * (X ((0,R),n.val)).2 i ∂solid) =
        (R^2 * C R - 2 * ∫ r in Ioc 0 R, r * C r) / (2 * R^2) := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v X R hL Q C
  let a : QuotientPoint := (0,R)
  let Z (i : Axis) (y : Space3) := (X (a,y)).2 i
  let T (y : Space3) := tangentBlock D u.1 a y
  let m := flatRicciShift D v.1
  let m₁ (i : Axis) := flatRicciCutDerivative (m i)
  let m₂ (i : Axis) := flatRicciCutDerivative (m₁ i)
  let B := flatRicciNormalizedBlock D v.1
  let B₁ (r : ℝ) (y : Space3) : Mat3 :=
    Matrix.of fun i j => flatRicciCutDerivative (fun p => B p i j) ((0,r),y)
  let C₁ (r : ℝ) := ∫ n : Angle, dot3 (B₁ r n.val) (T n.val) ∂solid
  -- The Cartesian metric factor extends both reads smoothly to the vertex.
  let mHat (i : Axis) (p : FlatFaceRayPoint) :=
    -(p.1.2^2 * metricPair (V.K p) flatFaceClockVector (flatFaceUnitAngular p.2 i))
  let BHat (p : FlatFaceRayPoint) : Mat3 := Matrix.of fun i j =>
    p.1.2^2 * metricPair (V.K p) (flatFaceUnitAngular p.2 i) (flatFaceUnitAngular p.2 j)
  let M (r : ℝ) := ∫ n : Angle, ∑ i : Axis, m i ((0,r),n.val) * Z i n.val ∂solid
  let M₁ (r : ℝ) := ∫ n : Angle, ∑ i : Axis, m₁ i ((0,r),n.val) * Z i n.val ∂solid
  let M₂ (r : ℝ) := ∫ n : Angle, ∑ i : Axis, m₂ i ((0,r),n.val) * Z i n.val ∂solid
  let MH (r : ℝ) := ∫ n : Angle, ∑ i : Axis, mHat i ((0,r),n.val) * Z i n.val ∂solid
  let MH₁ (r : ℝ) := ∫ n : Angle, ∑ i : Axis,
    flatRicciCutDerivative (mHat i) ((0,r),n.val) * Z i n.val ∂solid
  let CH (r : ℝ) := ∫ n : Angle, dot3 (BHat ((0,r),n.val)) (T n.val) ∂solid
  let q (r : ℝ) := r^2 * (r*M₁ r-M r)
  let qH (r : ℝ) := r^2 * (r*MH₁ r-MH r)
  have hR : 0 < R := P.rim_pos
  have hp (r : ℝ) (hr : r ∈ Ioc 0 R) : ((0,r) : QuotientPoint) ∈ D.patch := D.chart.2.1 hr
  have ha : a ∈ D.patch := hp R ⟨hR,le_rfl⟩
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hNear (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) :
      ∀ᶠ s : ℝ in 𝓝 r, ((0,s) : QuotientPoint) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hr)
  have hClock (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) (n : Space3) :
      polarFrame D.q (0,r) n (1,0) 0 = flatFaceClockVector := by
    rw [P.vacuum_patch_frame hχ hz (0,r) hr]
    simp [flatFaceClockVector]
  have hAng (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) (n : Space3) (i : Axis) :
      polarFrame D.q (0,r) n 0 (axis i) = r • flatFaceUnitAngular n i := by
    rw [P.vacuum_patch_frame hχ hz (0,r) hr]
    simp [flatFaceUnitAngular]
  have hShift (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) (n : Space3) (i : Axis) :
      seedSphereShift D v.1 i ((0,r),n) = r*m i ((0,r),n) := by
    simp only [seedSphereShift,QG.Canonical.Null.tangentMix,hClock r hr,hAng r hr,m,flatRicciShift]
    have he := flatFaceMetricPair_scale (v.1 (radialMap D.q (0,r) n))
      flatFaceClockVector (flatFaceUnitAngular n i) 1 1 r
    rw [show metricPair (v.1 (radialMap D.q (0,r) n)) flatFaceClockVector
        (r • flatFaceUnitAngular n i) = _ from by simpa only [one_smul,one_mul] using he]
    ring
  have hmEq (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) (n : Angle) (i : Axis) :
      mHat i ((0,r),n.val) = m i ((0,r),n.val) := by
    have hKV : v.1 (radialMap D.q (0,r) n.val) = r^2 • V.K ((0,r),n.val) :=
      V.metric (0,r) hr n.val (hn n)
    simp only [mHat,m,flatRicciShift,hKV]
    congr 1
    simpa only [one_smul,mul_one] using
      (flatFaceMetricPair_scale (V.K ((0,r),n.val)) flatFaceClockVector
        (flatFaceUnitAngular n.val i) (r^2) 1 1).symm
  have hBEq (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) (n : Angle) :
      BHat ((0,r),n.val) = B ((0,r),n.val) := by
    have hr₀ : r ≠ 0 := hr.2.2.ne'
    have hKV : v.1 (radialMap D.q (0,r) n.val) = r^2 • V.K ((0,r),n.val) :=
      V.metric (0,r) hr n.val (hn n)
    ext i j
    simp only [BHat,B,flatRicciNormalizedBlock,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      QG.Canonical.Null.tangentBlock,hAng r hr,hKV,flatFaceMetricPair_scale]
    field_simp [hr₀]
  have hXu (n : Angle) : ContDiffAt ℝ 2 X (a,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz ha 2 (fun w => U.gauge.1 a ha w.val (hn w) 2) n
  have hZ (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (Z i) n.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n.val
      (((hXu n).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp n.val
        (contDiffAt_const.prodMk contDiffAt_id)).snd
  have hMetricU := P.vacuum_signedGreen_metricOnPatch hχ hz hRu hAu
    (fun s hs n h => U.gauge.1 s hs n h 3)
  have hMetric := P.vacuum_signedGreen_metricOnPatch hχ hz hRv hAv
    (fun s hs n h => V.gauge.1 s hs n h 3)
  have hT (n : Angle) (ij : Axis × Axis) :
      ContDiffAt ℝ 1 (fun y => T y ij.1 ij.2) n.val := by
    have hb₀ := flatRicci_normalizedBlock_contDiffAt D u.1 (p := (a,n.val)) ha (k := 2)
      (hMetricU a ha n.val (hn n)).1 ij.1 ij.2
    have hb := (hb₀.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp n.val
      (contDiffAt_const.prodMk contDiffAt_id)
    have he : (fun y => T y ij.1 ij.2) = fun y =>
        R^2 * flatRicciNormalizedBlock D u.1 (a,y) ij.1 ij.2 := by
      funext y
      simp only [flatRicciNormalizedBlock,Matrix.smul_apply,smul_eq_mul,a,T]
      field_simp [hR.ne']
    rw [he]
    exact contDiffAt_const.mul hb
  have hm (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) (n : Angle) (i : Axis) :
      ContDiffAt ℝ 2 (m i) ((0,r),n.val) :=
    (flatRicci_row_contDiffAt D v.1 hr (hMetric (0,r) hr n.val (hn n)).1).2.2 i
  have hm₁ (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) (n : Angle) (i : Axis) :
      ContDiffAt ℝ 1 (m₁ i) ((0,r),n.val) :=
    (((hm r hr n i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hB (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) (n : Angle) (i j : Axis) :
      ContDiffAt ℝ 2 (fun p => B p i j) ((0,r),n.val) :=
    flatRicci_normalizedBlock_contDiffAt D v.1 hr (hMetric (0,r) hr n.val (hn n)).1 i j
  have hK (r : ℝ) (hr : (0,r) ∈ P.U ×ˢ P.S) (hr₀ : 0 ≤ r) (n : Angle) (k : ℕ) (i j : Index) :
      ContDiffAt ℝ k (fun p => V.K p i j) ((0,r),n.val) :=
    (entry i j).contDiff.contDiffAt.comp ((0,r),n.val) (V.metricSmooth (0,r) hr hr₀ n.val k)
  have hmH (r : ℝ) (hr : (0,r) ∈ P.U ×ˢ P.S) (hr₀ : 0 ≤ r) (n : Angle) (i : Axis) :
      ContDiffAt ℝ 2 (mHat i) ((0,r),n.val) :=
    (((contDiffAt_fst.snd).pow 2).mul (flatRicci_metricPair_contDiffAt (hK r hr hr₀ n 2)
      contDiffAt_const (flatKomarVector_unitAngular_smooth 2 i))).neg
  have hBH (r : ℝ) (hr : (0,r) ∈ P.U ×ˢ P.S) (hr₀ : 0 ≤ r) (n : Angle) (i j : Axis) :
      ContDiffAt ℝ 1 (fun p => BHat p i j) ((0,r),n.val) :=
    ((contDiffAt_fst.snd).pow 2).mul (flatRicci_metricPair_contDiffAt (hK r hr hr₀ n 1)
      (flatKomarVector_unitAngular_smooth 1 i) (flatKomarVector_unitAngular_smooth 1 j))
  have hM (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) :=
    flatKomarVector_weightedDerivative (f := m) (g := Z)
      (fun n i => (hm r hr n i).of_le (by decide : (1 : ℕ∞ω) ≤ 2)) hZ
  have hM₁ (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) :=
    flatKomarVector_weightedDerivative (f := m₁) (g := Z) (hm₁ r hr) hZ
  have hMH (r : ℝ) (hr : (0,r) ∈ P.U ×ˢ P.S) (hr₀ : 0 ≤ r) :=
    flatKomarVector_weightedDerivative (f := mHat) (g := Z)
      (fun n i => (hmH r hr hr₀ n i).of_le (by decide : (1 : ℕ∞ω) ≤ 2)) hZ
  have hMH₁ (r : ℝ) (hr : (0,r) ∈ P.U ×ˢ P.S) (hr₀ : 0 ≤ r) :=
    flatKomarVector_weightedDerivative (f := fun i => flatRicciCutDerivative (mHat i)) (g := Z)
      (fun n i => (((hmH r hr hr₀ n i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)) hZ
  have hC (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) : HasDerivAt C (C₁ r) r := by
    have h := (flatKomarVector_weightedDerivative
      (f := fun ij : Axis × Axis => fun p => B p ij.1 ij.2)
      (g := fun ij y => T y ij.1 ij.2)
      (fun n ij => (hB r hr n ij.1 ij.2).of_le (by decide : (1 : ℕ∞ω) ≤ 2)) hT).2.2
    simpa only [Fintype.sum_prod_type,dot3,B₁,Matrix.of_apply,C,C₁,B,T,a] using h
  have hCH (r : ℝ) (hr : (0,r) ∈ P.U ×ˢ P.S) (hr₀ : 0 ≤ r) : ContinuousAt CH r := by
    have h := (flatKomarVector_weightedDerivative
      (f := fun ij : Axis × Axis => fun p => BHat p ij.1 ij.2)
      (g := fun ij y => T y ij.1 ij.2) (fun n ij => hBH r hr hr₀ n ij.1 ij.2) hT).2.2
    have he : (fun s => ∫ n : Angle, ∑ ij : Axis × Axis,
        BHat ((0,s),n.val) ij.1 ij.2 * T n.val ij.1 ij.2 ∂solid) = CH := by
      funext s
      simp only [Fintype.sum_prod_type,dot3,CH]
    rw [he] at h
    exact h.continuousAt
  have hMEq (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) : MH =ᶠ[𝓝 r] M := by
    filter_upwards [hNear r hr] with s hs
    exact integral_congr_ae (.of_forall fun n => Finset.sum_congr rfl fun i _ => by rw [hmEq s hs n i])
  have hCHEq (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) : CH =ᶠ[𝓝 r] C := by
    filter_upwards [hNear r hr] with s hs
    exact integral_congr_ae (.of_forall fun n => by
      change dot3 (BHat ((0,s),n.val)) (T n.val) = dot3 (B ((0,s),n.val)) (T n.val)
      rw [hBEq s hs n])
  have hqEq (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) : qH =ᶠ[𝓝 r] q := by
    filter_upwards [hNear r hr] with s hs
    have hpS : (0,s) ∈ P.U ×ˢ P.S := ⟨hs.1,hs.2.1⟩
    have he : MH₁ s = M₁ s := ((hMH s hpS hs.2.2.le).2.2.congr_of_eventuallyEq
      (hMEq s hs).symm).unique (hM s hs).2.2
    simp only [qH,q,he,(hMEq s hs).eq_of_nhds]
  have hVac := P.vacuum_face hχ hz
  obtain ⟨_,_,_,_,_,_,hEuler⟩ := P.signedGreen_bondiEuler hχ hz hRv hAv V.gauge
  have hPhysical (s : QuotientPoint) (hs : s ∈ D.patch) (n : Space3) (h : ‖n‖ = 1) :
      ContDiffAt ℝ 3 V.ξ (radialMap D.q s n) ∧ ricciVariation D.g v.1 (radialMap D.q s n) = 0 := by
    refine ⟨V.gauge.1 s hs n h 3, ?_⟩
    have hS := (P.seedRicciPhysicalPatch_geometry hχ hz _).mpr ⟨s,hs,n,h,rfl⟩
    have hE : ∀ i j, metricScalarRicciVariation c.gamma D.g v.1 D.field v.2
        (radialMap D.q s n) i j = 0 := (hEuler _ hS).2.1
    have hField : D.field = 0 := hVac.scalar
    have hScalar (i : Index) : d4 D.field i (radialMap D.q s n) = 0 := by
      rw [hField]
      simp [d4,Pi.zero_def]
    ext i j
    simpa only [metricScalarRicciVariation,hScalar,mul_zero,zero_mul,add_zero,sub_zero,
      Matrix.zero_apply] using hE i j
  have hLaw (r : ℝ) (hr : r ∈ Ioc 0 R) :
      HasDerivAt q (r^2 * C₁ r / (2*R^2)) r := by
    have hpr := hp r hr
    let flux (n : Angle) := ∑ i : Axis, flatRicciMixedFlux D v.1 r i n.val * Z i n.val
    let W (n : Angle) := ∑ i : Axis, flatFaceSphereTensorDiv (B₁ r) i n.val * Z i n.val
    let F (f : Axis → FlatFaceRayPoint → ℝ) (n : Angle) :=
      ∑ i : Axis, f i ((0,r),n.val) * Z i n.val
    have hF₀ : Integrable (F m) solid := (hM r hpr).1
    have hF₁ : Integrable (F m₁) solid := (hM r hpr).2.1
    have hF₂ : Integrable (F m₂) solid := (hM₁ r hpr).2.1
    have hIntFlux : (∫ n : Angle, flux n ∂solid) = r^3*M₂ r + 2*r^2*M₁ r - 2*r*M r := by
      have he (n : Angle) : flux n = r^3*F m₂ n + 2*r^2*F m₁ n - 2*r*F m n := by
        simp only [flux,flatRicciMixedFlux,m,m₁,m₂,F,Finset.mul_sum,
          ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hSum : Integrable (fun n => r^3*F m₂ n + 2*r^2*F m₁ n) solid :=
        (hF₂.const_mul (r^3)).add (hF₁.const_mul (2*r^2))
      rw [integral_congr_ae (.of_forall he), integral_sub hSum (hF₀.const_mul (2*r)),
        integral_add (hF₂.const_mul (r^3)) (hF₁.const_mul (2*r^2))]
      simp only [integral_const_mul,F,M,M₁,M₂]
    have hPoint (n : Angle) : flux n = -r^2 * W n := by
      have hRows := (P.vacuum_signedGreen_intrinsicRicciRows hχ hz hRv hAv V.bondi
        hPhysical r hpr n.val (hn n)).1
      have hPart (i : Axis) :
          flatFaceSpherePartial (fun y => flatRicciLapse D v.1 ((0,r),y)) i n.val = 0 :=
        flatKomarVector_partial_zero (hL r hr) (hn n)
          (((flatRicci_row_contDiffAt D v.1 hpr (hMetric (0,r) hpr n.val (hn n)).1).1.comp n.val
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt two_ne_zero) i
      change ∀ i : Axis, flatRicciMixedFlux D v.1 r i n.val +
        2*r*flatFaceSpherePartial (fun y => flatRicciLapse D v.1 ((0,r),y)) i n.val +
        r^2*flatFaceSphereTensorDiv (B₁ r) i n.val = 0 at hRows
      simp only [hPart,mul_zero,add_zero] at hRows
      simp only [flux,W,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_neg_iff_add_eq_zero.mpr (hRows i)]
      ring
    have hAdj (n : Angle) : (B₁ r n.val).IsSymm ∧ TTproject n.val (B₁ r n.val) = B₁ r n.val :=
      (P.vacuum_normalizedBlock_radialScreen hχ hz v.1 V.bondi hMetric (0,r) hpr n.val (hn n)).2.2
    have hB₁ (n : Angle) (i j : Axis) : ContDiffAt ℝ 1 (fun y => B₁ r y i j) n.val :=
      (((hB r hpr n i j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).comp n.val
        (contDiffAt_const.prodMk contDiffAt_id)
    have hS := P.signedGreen_komarSphere_adjoint hχ hz hJu hRu hAu U.gauge U.bondi (B₁ r) hAdj hB₁
    change (∫ n : Angle, W n ∂solid) = -(C₁ r)/(2*R^2) at hS
    have hFlux := integral_congr_ae (μ := solid) (.of_forall hPoint)
    rw [integral_const_mul, hS] at hFlux
    have hFlux' : (∫ n : Angle, flux n ∂solid) = r^2*C₁ r/(2*R^2) := by
      rw [hFlux]
      ring
    have h0 : HasDerivAt M (M₁ r) r := (hM r hpr).2.2
    have h1 : HasDerivAt M₁ (M₂ r) r := (hM₁ r hpr).2.2
    refine ((((hasDerivAt_id' r).pow 2).mul (((hasDerivAt_id' r).mul h1).sub h0))).congr_deriv ?_
    rw [← hFlux', hIntFlux]
    simp [Pi.pow_apply]
    ring
  have hCut (r : ℝ) (hr : r ∈ Ioc 0 R) (n : Angle) (i : Axis) :
      Q r i n.val = r^2*(r*m₁ i ((0,r),n.val)-m i ((0,r),n.val)) := by
    have hpr := hp r hr
    let f := seedSphereShift D v.1 i
    have hf := (seedSphere_fields_contDiffAt D v.1 (p := ((0,r),n.val)) hpr
      (k := 2) (hMetric (0,r) hpr n.val (hn n)).1
      (P.seedSphere_V_contDiffAt hχ hz (0,r) hpr 2)).2.2 i
    have hmD := flatRicci_cutDerivative_hasDerivAt ((hm r hpr n i).differentiableAt two_ne_zero)
    have hfD := flatRicci_cutDerivative_hasDerivAt (hf.differentiableAt two_ne_zero)
    have hEq : (fun s => f ((0,s),n.val)) =ᶠ[𝓝 r]
        (fun s => s*m i ((0,s),n.val)) := by
      filter_upwards [hNear r hpr] with s hs
      exact hShift s hs n.val i
    have hD := hfD.unique (((hasDerivAt_id' r).mul hmD).congr_of_eventuallyEq hEq)
    change flatRicciCutDerivative f ((0,r),n.val) =
      1*m i ((0,r),n.val)+r*m₁ i ((0,r),n.val) at hD
    change r^2*(flatRicciCutDerivative f ((0,r),n.val)-2*f ((0,r),n.val)/r) = _
    rw [hD,show f ((0,r),n.val) = _ from hShift r hpr n.val i]
    field_simp [hr.1.ne']
    ring
  have hRim : (∫ n : Angle, ∑ i : Axis, Q R i n.val * Z i n.val ∂solid) = q R := by
    have hpr := hp R ⟨hR,le_rfl⟩
    simp_rw [hCut R ⟨hR,le_rfl⟩]
    simp only [q,sub_mul,mul_assoc,← Finset.mul_sum,Finset.sum_sub_distrib,
      integral_const_mul]
    rw [integral_sub ((hM R hpr).2.1.const_mul R) (hM R hpr).1, integral_const_mul]
  have hI (r : ℝ) (hr : r ∈ Icc 0 R) : (0,r) ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc hr⟩
  have hqH : ContinuousOn qH (Icc 0 R) := by
    intro r hr
    have h0 := (hMH r (hI r hr) hr.1).2.2.continuousAt
    have h1 := (hMH₁ r (hI r hr) hr.1).2.2.continuousAt
    exact ((continuousAt_id.pow 2).mul ((continuousAt_id.mul h1).sub h0)).continuousWithinAt
  have hCHC : ContinuousOn CH (Icc 0 R) :=
    fun r hr => (hCH r (hI r hr) hr.1).continuousWithinAt
  have hRad := flatKomarVector_radial hR hqH (by simp [qH]) hCHC (C₁ := C₁)
    (fun r hr => by
      have hr' : r ∈ Ioc 0 R := ⟨hr.1,hr.2.le⟩
      exact ⟨(hC r (hp r hr')).congr_of_eventuallyEq (hCHEq r (hp r hr')),
        (hLaw r hr').congr_of_eventuallyEq (hqEq r (hp r hr'))⟩)
  rw [(hqEq R ha).eq_of_nhds, (hCHEq R ha).eq_of_nhds] at hRad
  have hCEq : (∫ r in Ioc 0 R, r * CH r) = ∫ r in Ioc 0 R, r * C r :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr => by
      rw [(hCHEq r (hp r hr)).eq_of_nhds]
  change (∫ n : Angle, ∑ i : Axis, Q R i n.val * Z i n.val ∂solid) = _
  rw [hRim,hRad,hCEq]

end QG.Scalar.Laboratory
