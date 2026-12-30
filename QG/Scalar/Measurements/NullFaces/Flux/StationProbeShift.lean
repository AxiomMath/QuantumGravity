import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurrent
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarVectorCalc
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereFields
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

/-! Radial derivatives and vertex limits for the mixed Komar probe. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null hiding tangentBlock tangentMix
open QG.Canonical.Null (completeIn tangentBlock tangentMix)
open QG.Scalar.Barriers
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatKomarVector_weightedDerivative
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarVectorCalc
open private flatRicci_cutDerivative_hasDerivAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
open private flatFaceMetricPair_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove
open private seedBondi_pair_at from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCommonMove
open private seedTrace_screenBlock_smoothAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationProbe_cutSmooth {F : FlatFaceRayPoint → ℝ} {p : FlatFaceRayPoint}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 1 (flatRicciCutDerivative F) p :=
  ((hF.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)

/-- The two radial derivatives are the mixed flux and block jet. The
signed quadratic metric witness extends both integrated currents to zero. -/
theorem SeedDiamondRawInputs.stationProbeShift
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let X := P.polarLieCoordinate U.ξ
        let R := D.rim
        let A := fun n : Angle => X ((0,R),n.val)
        let W := fun (r : ℝ) (n : Angle) =>
          r^2 * (∑ i : Axis, seedSphereMixedFlux D v.1 r i n.val * (A n).2 i) +
          2/R * (A n).1.2 * (2*r * seedRicciLapse D v.1 ((0,r),n.val) +
            r^2 * flatRicciCutDerivative (seedRicciLapse D v.1) ((0,r),n.val))
        (∀ r ∈ Ioc 0 R,
          HasDerivAt (stationProbeCurrent D v X) (∫ n : Angle, W r n ∂solid) r ∧
          HasDerivAt (stationProbeBlock D u v) (stationProbeBlockJet D u v r) r) ∧
        Tendsto (stationProbeCurrent D v X) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (stationProbeBlock D u v) (𝓝[>] 0) (𝓝 0) := by
  intro D Ju Ru Au Jv Rv Av _hJu hRu hAu hRv hAv U V u v X R A W
  let a : QuotientPoint := (0,R)
  let T (n : Space3) := tangentBlock D u.1 a n
  let Z (i : Axis) (n : Space3) := (X (a,n)).2 i
  let β (n : Space3) := (X (a,n)).1.2
  let k (q : QuotientPoint) := D.k q
  let m := seedSphereShift D v.1
  let L := seedRicciLapse D v.1
  let momentum (M : Axis → FlatFaceRayPoint → ℝ) (i : Axis) (p : FlatFaceRayPoint) :=
    (p.1.2^2 * flatRicciCutDerivative (M i) p - 2 * p.1.2 * M i p) / k p.1
  let current (M : Axis → FlatFaceRayPoint → ℝ) (N : FlatFaceRayPoint → ℝ)
      (p : FlatFaceRayPoint) :=
    (∑ i : Axis, momentum M i p * Z i p.2) + 2/R * β p.2 * (p.1.2^2 * N p)
  have hR : 0 < R := P.rim_pos
  have hp (r : ℝ) (hr : r ∈ Ioc 0 R) : ((0,r) : QuotientPoint) ∈ D.patch := D.chart.2.1 hr
  have ha : a ∈ D.patch := hp R ⟨hR,le_rfl⟩
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hNear (r : ℝ) (hr : ((0,r) : QuotientPoint) ∈ D.patch) :
      ∀ᶠ s : ℝ in 𝓝 r, ((0,s) : QuotientPoint) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hr)
  have hκ (q : QuotientPoint) (hq : q ∈ P.U ×ˢ P.S) (j : ℕ) : ContDiffAt ℝ j k q :=
    (contDiffOn_infty.mp P.fields.smooth.1 j).contDiffAt ((P.open_u.prod P.open_s).mem_nhds hq)
  have hk (q : QuotientPoint) (hq : q ∈ P.U ×ˢ P.S) : k q ≠ 0 := (P.fields.k_pos q hq).ne'
  have hX (n : Angle) : ContDiffAt ℝ 1 (fun y : Space3 => X (a,y)) n.val :=
    (P.polarLieCoordinate_smooth_cut hχ hz ha 1 (fun w => U.gauge.1 a ha w.val (hn w) 1) n).comp
      n.val (contDiffAt_const.prodMk contDiffAt_id)
  have hZ (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (Z i) n.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n.val (hX n).snd
  have hβ (n : Angle) : ContDiffAt ℝ 1 β n.val := (hX n).fst.snd
  have hRegU := P.seedSphere_signed_regular hχ hz hRu hAu U.gauge
  have hRegV := P.seedSphere_signed_regular hχ hz hRv hAv V.gauge
  have hT (n : Angle) (i j : Axis) : ContDiffAt ℝ 1 (fun y => T y i j) n.val := by
    have he : (fun y => T y i j) = fun y => R^2 * seedSphereBlock D u.1 (a,y) i j := by
      funext y
      simp only [T, seedSphereBlock, Matrix.smul_apply, smul_eq_mul, a]
      field_simp [hR.ne']
    rw [he]
    exact contDiffAt_const.mul ((seedSphere_block_contDiffAt D u.1 (p := (a,n.val)) ha
      (hRegU a ha n.val (hn n) 1).1 i j).comp n.val (contDiffAt_const.prodMk contDiffAt_id))
  have hFields (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) :=
    seedSphere_fields_contDiffAt D v.1 (p := (q,n.val)) hq
      (hRegV q hq n.val (hn n) 2).1 (P.seedSphere_V_contDiffAt hχ hz q hq 2)
  have hCurrentSmooth {M : Axis → FlatFaceRayPoint → ℝ} {N : FlatFaceRayPoint → ℝ}
      {q : QuotientPoint} (hq : q ∈ P.U ×ˢ P.S) (n : Angle)
      (hM : ∀ i, ContDiffAt ℝ 2 (M i) (q,n.val)) (hN : ContDiffAt ℝ 1 N (q,n.val)) :
      ContDiffAt ℝ 1 (current M N) (q,n.val) := by
    have hr : ContDiffAt ℝ 1 (fun p : FlatFaceRayPoint => p.1.2) (q,n.val) :=
      contDiffAt_fst.snd
    have hK : ContDiffAt ℝ 1 (fun p : FlatFaceRayPoint => k p.1) (q,n.val) :=
      (hκ q hq 1).comp (q,n.val) contDiffAt_fst
    unfold current momentum
    exact (ContDiffAt.sum fun i _ =>
      ((((hr.pow 2).mul (stationProbe_cutSmooth (hM i))).sub
        (((contDiffAt_const (c := (2 : ℝ))).mul hr).mul ((hM i).of_le (by decide)))).div hK (hk q hq) |>.mul
        ((hZ n i).comp (q,n.val) contDiffAt_snd))).add
      (((contDiffAt_const (c := 2/R)).mul ((hβ n).comp (q,n.val) contDiffAt_snd)).mul
        ((hr.pow 2).mul hN))
  have hCurrentEq (r : ℝ) (hr : r ≠ 0) :
      stationProbeCurrent D v X r = ∫ n : Angle, current m L ((0,r),n.val) ∂solid := by
    unfold stationProbeCurrent
    apply integral_congr_ae
    refine .of_forall fun n => ?_
    simp only [current, momentum, Z, β, a, k, R, m, L, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [div_eq_mul_inv]
    field_simp [hr]
  have hDeriv (r : ℝ) (hr : r ∈ Ioc 0 R) :
      HasDerivAt (stationProbeCurrent D v X) (∫ n : Angle, W r n ∂solid) r ∧
      HasDerivAt (stationProbeBlock D u v) (stationProbeBlockJet D u v r) r := by
    have hpr := hp r hr
    have hRaw : (0,r) ∈ P.U ×ˢ P.S := ⟨hpr.1,hpr.2.1⟩
    have hF (n : Angle) : ContDiffAt ℝ 1 (current m L) ((0,r),n.val) :=
      hCurrentSmooth hRaw n (hFields (0,r) hpr n).2.2
        ((hFields (0,r) hpr n).1.of_le (by decide))
    constructor
    · refine ((flatRicciCut_integral_hasDerivAt hF).congr_of_eventuallyEq ?_).congr_deriv ?_
      · exact (hNear r hpr).mono fun s hs => hCurrentEq s hs.2.2.ne'
      · apply integral_congr_ae
        refine .of_forall fun n => ?_
        apply (flatRicci_cutDerivative_hasDerivAt (hF n).differentiableAt_one).unique
        have hK : HasDerivAt (fun s => k (0,s)) (deriv (fun s => k (0,s)) r) r :=
          (((hκ (0,r) hRaw 1).differentiableAt_one).comp r
            ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt
        have hMom (i : Axis) : HasDerivAt (fun s => momentum m i ((0,s),n.val))
            (r^2 * seedSphereMixedFlux D v.1 r i n.val) r := by
          have hm := (hFields (0,r) hpr n).2.2 i
          have h₀ := flatRicci_cutDerivative_hasDerivAt (hm.differentiableAt two_ne_zero)
          have h₁ := flatRicci_cutDerivative_hasDerivAt (stationProbe_cutSmooth hm).differentiableAt_one
          have hId := hasDerivAt_id' r
          refine ((((hId.pow 2).mul h₁).sub ((hId.const_mul 2).mul h₀)).div hK (hk _ hRaw)).congr_deriv ?_
          simp only [seedSphereMixedFlux, seedSphereMixedFluxAt, k, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
          have hK₀ : D.k (0,r) ≠ 0 := hk _ hRaw
          field_simp [hr.1.ne', hK₀]
          ring
        have hL := flatRicci_cutDerivative_hasDerivAt
          ((hFields (0,r) hpr n).1.differentiableAt two_ne_zero)
        have hAll := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (hMom i).mul_const (Z i n.val)).add
            ((((hasDerivAt_id' r).pow 2).mul hL).const_mul (2/R * β n.val))
        refine hAll.congr_deriv ?_
        norm_num [W, A, Z, β, a, Pi.pow_apply, Finset.mul_sum, mul_assoc]
    · have h := (flatKomarVector_weightedDerivative
        (f := fun ij : Axis × Axis => fun p => seedSphereBlock D v.1 p ij.1 ij.2)
        (g := fun ij y => T y ij.1 ij.2)
        (fun n ij => seedSphere_block_contDiffAt D v.1 (p := ((0,r),n.val)) hpr
          (hRegV (0,r) hpr n.val (hn n) 1).1 ij.1 ij.2)
        (fun n ij => hT n ij.1 ij.2)).2.2
      change HasDerivAt (fun s => ∫ n : Angle, ∑ i : Axis, ∑ j : Axis,
          seedSphereBlock D v.1 ((0,s),n.val) i j * T n.val i j ∂solid)
        (∫ n : Angle, ∑ i : Axis, ∑ j : Axis,
          flatRicciCutDerivative (fun p => seedSphereBlock D v.1 p i j) ((0,r),n.val) *
            T n.val i j ∂solid) r
      simpa only [Fintype.sum_prod_type] using h
  -- The signed metric and the smooth coordinate frames give extensions at r = 0.
  let t := seedBondiRayTangent P.q (1,0)
  let s := seedBondiRayTangent P.q (0,1)
  let w (i : Axis) := seedBondiScreen P.q (axis i)
  let mHat (i : Axis) (p : FlatFaceRayPoint) :=
    -(p.1.2^3 * metricPair (V.K p) (t p) (w i p))
  let lHat (p : FlatFaceRayPoint) := -(p.1.2^2 * metricPair (V.K p) (t p) (s p)) / k p.1
  let bHat (p : FlatFaceRayPoint) := p.1.2^2 • seedTraceScreenBlock P.q V.K p
  have hZone (q : QuotientPoint) (hq : q ∈ P.U ×ˢ P.S) (n : Angle) :
      seedAxis_region P.U P.S ∈ 𝓝 (q,n.val) :=
    (seedAxis_region_open P.open_u P.open_s).mem_nhds ⟨hq,mem_univ _⟩
  have hSmooth (q : QuotientPoint) (hq : q ∈ P.U ×ˢ P.S) (h0 : 0 ≤ q.2) (n : Angle) :
      (∀ i, ContDiffAt ℝ 2 (mHat i) (q,n.val)) ∧ ContDiffAt ℝ 1 lHat (q,n.val) ∧
        ∀ i j, ContDiffAt ℝ 1 (fun p => bHat p i j) (q,n.val) := by
    have ht := (P.bondiRayTangent_smooth (1,0) 2).contDiffAt (hZone q hq n)
    have hs := (P.bondiRayTangent_smooth (0,1) 2).contDiffAt (hZone q hq n)
    have hK := V.metricSmooth q hq h0 n.val 2
    have hRadius : ContDiffAt ℝ 2 (fun p : FlatFaceRayPoint => p.1.2) (q,n.val) :=
      contDiffAt_fst.snd
    refine ⟨fun i => ?_, ?_, fun i j => ?_⟩
    · exact ((hRadius.pow 3).mul
        (seedBondi_pair_at hK ht ((P.bondiScreen_smooth (axis i) 2).contDiffAt (hZone q hq n)))).neg
    · exact ((((hRadius.pow 2).mul (seedBondi_pair_at hK ht hs)).neg).div
        ((hκ q hq 2).comp (q,n.val) contDiffAt_fst) (hk q hq)).of_le (by decide)
    · simp only [bHat, Matrix.smul_apply, smul_eq_mul]
      exact ((hRadius.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).pow 2).mul
        (seedTrace_screenBlock_smoothAt P hq n.val 1 (hK.of_le (by decide)) i j)
  have hHatEq (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) :
      (∀ i, m i (q,n.val) = mHat i (q,n.val)) ∧ L (q,n.val) = lHat (q,n.val) ∧
        seedSphereBlock D v.1 (q,n.val) = bHat (q,n.val) := by
    have hRaw : q ∈ P.U ×ˢ P.S := ⟨hq.1,hq.2.1⟩
    have hV : v.1 (radialMap P.q q n.val) = q.2^2 • V.K (q,n.val) :=
      V.metric q hq n.val (hn n)
    have hDq : D.q = P.q := rfl
    refine ⟨fun i => ?_, ?_, ?_⟩
    · unfold m seedSphereShift tangentMix
      rw [hDq, hV, P.bondiRayTangent_eq, P.bondiScreen_eq hRaw,
        ← one_smul ℝ (seedBondiRayTangent P.q (1,0) (q,n.val)), flatFaceMetricPair_scale]
      change -(q.2^2 * 1 * q.2 * _) = - (q.2^3 * _)
      ring
    · unfold L seedRicciLapse
      rw [hDq, hV, P.bondiRayTangent_eq, P.bondiRayTangent_eq]
      have he := flatFaceMetricPair_scale (V.K (q,n.val)) (t (q,n.val)) (s (q,n.val)) (q.2^2) 1 1
      rw [show metricPair (q.2^2 • V.K (q,n.val)) (t (q,n.val)) (s (q,n.val)) = _ from
        by simpa only [one_smul,mul_one] using he]
    · have h := P.traceScreenBlock_scale hχ hz V.K v hRaw n.val hV
      change tangentBlock D v.1 q n.val = _ at h
      change (q.2^2)⁻¹ • tangentBlock D v.1 q n.val = _
      rw [h, smul_smul]
      congr 1
      field_simp [(show 0 < q.2 from hq.2.2).ne']
  have hCurrentHatEq (r : ℝ) (hr : (0,r) ∈ D.patch) :
      stationProbeCurrent D v X r =
        ∫ n : Angle, current mHat lHat ((0,r),n.val) ∂solid := by
    rw [hCurrentEq r hr.2.2.ne']
    refine integral_congr_ae (.of_forall fun n => ?_)
    obtain ⟨hm, hL, _⟩ := hHatEq (0,r) hr n
    have hm₁ (i : Axis) : flatRicciCutDerivative (m i) ((0,r),n.val) =
        flatRicciCutDerivative (mHat i) ((0,r),n.val) := by
      have hmD := flatRicci_cutDerivative_hasDerivAt
        (((hFields (0,r) hr n).2.2 i).differentiableAt two_ne_zero)
      have hHat := (hSmooth (0,r) ⟨hr.1,hr.2.1⟩ hr.2.2.le n).1 i
      have hHatD := flatRicci_cutDerivative_hasDerivAt (hHat.differentiableAt two_ne_zero)
      exact hmD.unique (hHatD.congr_of_eventuallyEq
        ((hNear r hr).mono fun y hy => (hHatEq (0,y) hy n).1 i))
    simp only [current, momentum, hm, hm₁, hL]
  have hRaw₀ : ((0,0) : QuotientPoint) ∈ P.U ×ˢ P.S :=
    ⟨P.zero_u,P.arc ⟨le_rfl,hR.le⟩⟩
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 R := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact ⟨hr.1,hr.2.le⟩
  refine ⟨hDeriv, ?_, ?_⟩
  · have hF (n : Angle) : ContDiffAt ℝ 1 (current mHat lHat) ((0,0),n.val) :=
      hCurrentSmooth hRaw₀ n (hSmooth (0,0) hRaw₀ le_rfl n).1 (hSmooth (0,0) hRaw₀ le_rfl n).2.1
    have hLim := (flatRicciCut_integral_hasDerivAt hF).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hEq : (fun r => ∫ n : Angle, current mHat lHat ((0,r),n.val) ∂solid) =ᶠ[𝓝[>] 0]
        stationProbeCurrent D v X := hPos.mono fun r hr => (hCurrentHatEq r (hp r hr)).symm
    simpa only [current, momentum, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero,
      sub_zero, zero_div, Finset.sum_const_zero, add_zero, integral_zero] using hLim.congr' hEq
  · let C (p : FlatFaceRayPoint) := dot3 (bHat p) (T p.2)
    have hC (n : Angle) : ContDiffAt ℝ 1 C ((0,0),n.val) := by
      unfold C dot3
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ((hSmooth (0,0) hRaw₀ le_rfl n).2.2 i j).mul
          ((hT n i j).comp ((0,0),n.val) contDiffAt_snd)
    have hLim := (flatRicciCut_integral_hasDerivAt hC).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hEq : (fun r => ∫ n : Angle, C ((0,r),n.val) ∂solid) =ᶠ[𝓝[>] 0]
        stationProbeBlock D u v := hPos.mono fun r hr =>
      integral_congr_ae (.of_forall fun n => by
        change dot3 (bHat ((0,r),n.val)) (T n.val) = dot3 (seedSphereBlock D v.1 ((0,r),n.val)) (T n.val)
        rw [(hHatEq (0,r) (hp r hr) n).2.2])
    simpa [C,bHat,dot3] using hLim.congr' hEq

end QG.Scalar.Laboratory
