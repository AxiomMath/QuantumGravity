import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocalTip

/-! Smooth axis factors for the projected metric reads of the quadratic moved field. -/

noncomputable section

open Set MeasureTheory Metric QG.ScalarModel
open QG.ScalarModel.Null hiding tangentBlock tangentMix
open QG.Canonical.Null (tangentBlock tangentMix)
open QG.Scalar.Barriers (dot3_scale)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedTrace_integral_smoothAt seedTrace_project_shear_smoothAt
  seedTrace_screenBlock_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private seedBondi_pair_at from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCommonMove
open private flatFaceMetricPair_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private flatRicci_readScalar_linear from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows
open private oddEnergy_tensorWeight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private seedMasterOddShear_read from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddRead

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The quadratic metric coefficient supplies the smooth factors of the six metric reads
at every vertex of the physical quotient chart. -/
theorem SeedDiamondRawInputs.seedMaster_axisMetric
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {v : Metric4} {K : FlatFaceRayPoint → Tensor}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)) :
    let D := P.realize hχ hz
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      v (radialMap D.q a n) = a.2^2 • K (a,n)) →
    ∀ (H : Harmonics) (j : ModeIndex), ∃ X U L C Y W : QuotientPoint → ℝ,
      (∀ u ∈ P.U, ContDiffAt ℝ 2 X (u,0) ∧ ContDiffAt ℝ 2 U (u,0) ∧
        ContDiffAt ℝ 2 L (u,0) ∧ ContDiffAt ℝ 2 C (u,0) ∧
        ContDiffAt ℝ 2 Y (u,0) ∧ ContDiffAt ℝ 2 W (u,0)) ∧
      ∀ q ∈ D.patch,
        seedMasterReadShear D H j v q = q.2^2 * X q ∧
        seedMasterReadShift D H j v q = q.2 * U q ∧
        seedMasterReadLapse D H j v q = q.2^2 * L q ∧
        seedMasterReadClock D H j v q = q.2^3 * C q - D.V q * seedMasterReadLapse D H j v q ∧
        seedProjectedOddShear D H j v q / q.2^2 = q.2^2 * Y q ∧
        seedMasterReadOddShift D H j v q = q.2 * W q := by
  intro D hMetric H j
  let t := seedBondiRayTangent P.q (1,0)
  let s := seedBondiRayTangent P.q (0,1)
  let w (i : Axis) := seedBondiScreen P.q (axis i)
  let B := seedTraceScreenBlock P.q K
  let lapse (p : FlatFaceRayPoint) := -metricPair (K p) (t p) (s p) / P.fields.k p.1
  let clock (p : FlatFaceRayPoint) := -metricPair (K p) (t p) (t p) / P.fields.k p.1
  let mix (i : Axis) (p : FlatFaceRayPoint) := -metricPair (K p) (t p) (w i p)
  let shear (T : Space3 → Mat3) (N : ℝ) (q : QuotientPoint) :=
    (∫ n : Angle, dot3 (B (q,n.val)) (T n.val) ∂solid) / N
  let shift (G : Vector3) (p : FlatFaceRayPoint) :=
    ∑ i : Axis, mix i p * G i p.2
  let shiftRead (G : Vector3) (q : QuotientPoint) :=
    (∫ n : Angle, shift G (q,n.val) ∂solid) / angular j
  let X := shear (sphereHess (H.atMode j)) (angular j * (angular j - 2))
  let U := shiftRead (fun i n => sphereGradient (H.atMode j) n i)
  let L (q : QuotientPoint) := readScalar H j (fun n => lapse (q,n))
  let C (q : QuotientPoint) := readScalar H j (fun n => clock (q,n))
  let Y := shear (oddHarmonic (H.atMode j)) (2 * angular j * (angular j - 2))
  let W := shiftRead (fun i n => oddCurl (H.atMode j) n i)
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hNorm (n : Angle) : n.val ≠ 0 := norm_ne_zero_iff.mp ((hUnit n).trans_ne one_ne_zero)
  have hPair {q : QuotientPoint} (hq : q ∈ P.U ×ˢ P.S) (hr : 0 ≤ q.2) (n : Angle)
      {F G : FlatFaceRayPoint → Four}
      (hF : ContDiffAt ℝ 2 F (q,n.val)) (hG : ContDiffAt ℝ 2 G (q,n.val)) :
      ContDiffAt ℝ 2 (fun p => metricPair (K p) (F p) (G p)) (q,n.val) :=
    seedBondi_pair_at (hK q hq hr n.val 2) hF hG
  have hRegion {q : QuotientPoint} (hq : q ∈ P.U ×ˢ P.S) (n : Angle) :
      seedAxis_region P.U P.S ∈ 𝓝 (q,n.val) :=
    (seedAxis_region_open P.open_u P.open_s).mem_nhds ⟨hq,mem_univ _⟩
  have hTangent {q : QuotientPoint} (hq : q ∈ P.U ×ˢ P.S) (n : Angle) (a : QuotientPoint) :
      ContDiffAt ℝ 2 (seedBondiRayTangent P.q a) (q,n.val) :=
    (P.bondiRayTangent_smooth a 2).contDiffAt (hRegion hq n)
  have hKappa {q : QuotientPoint} (hq : q ∈ P.U ×ˢ P.S) (n : Angle) :
      ContDiffAt ℝ 2 (fun p : FlatFaceRayPoint => P.fields.k p.1) (q,n.val) :=
    ((contDiffOn_infty.mp P.fields.smooth.1 2).contDiffAt
      ((P.open_u.prod P.open_s).mem_nhds hq)).comp (q,n.val) contDiffAt_fst
  have hLapse {q : QuotientPoint} (hq : q ∈ P.U ×ˢ P.S) (hr : 0 ≤ q.2) (n : Angle) :
      ContDiffAt ℝ 2 lapse (q,n.val) :=
    (hPair hq hr n (hTangent hq n (1,0)) (hTangent hq n (0,1))).neg.div
      (hKappa hq n) (P.fields.k_pos q hq).ne'
  have hClock {q : QuotientPoint} (hq : q ∈ P.U ×ˢ P.S) (hr : 0 ≤ q.2) (n : Angle) :
      ContDiffAt ℝ 2 clock (q,n.val) :=
    (hPair hq hr n (hTangent hq n (1,0)) (hTangent hq n (1,0))).neg.div
      (hKappa hq n) (P.fields.k_pos q hq).ne'
  refine ⟨X,U,L,C,Y,W,?_,?_⟩
  · intro u hu
    have hq : (u, (0 : ℝ)) ∈ P.U ×ˢ P.S := ⟨hu,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
    have hB (n : Angle) (i k : Axis) : ContDiffAt ℝ 2 (fun p => B p i k) ((u,0),n.val) :=
      seedTrace_screenBlock_smoothAt P hq n.val 2 (hK (u,0) hq le_rfl n.val 2) i k
    have hShift (G : Vector3) (hG : ∀ (n : Angle) (i : Axis), ContDiffAt ℝ 2 (G i) n.val) :
        ContDiffAt ℝ 2 (shiftRead G) (u,0) :=
      (seedTrace_integral_smoothAt (E := shift G) 2 fun n =>
        ContDiffAt.sum fun i _ =>
          (hPair hq le_rfl n (hTangent hq n (1,0))
            ((P.bondiScreen_smooth (axis i) 2).contDiffAt (hRegion hq n))).neg.mul
            ((hG n i).comp ((u,0),n.val) contDiffAt_snd)).div_const _
    have hScalar {F : FlatFaceRayPoint → ℝ} (hF : ∀ n : Angle, ContDiffAt ℝ 2 F ((u,0),n.val)) :
        ContDiffAt ℝ 2 (fun q => readScalar H j (fun n => F (q,n))) (u,0) :=
      seedTrace_integral_smoothAt (E := fun p => F p * H.atMode j p.2) 2 fun n =>
        (hF n).mul ((H.smooth j.degree j.component 2).contDiffAt.comp ((u,0),n.val) contDiffAt_snd)
    refine ⟨(seedTrace_project_shear_smoothAt H j 2 hB).div_const _,?_,
      hScalar (hLapse hq le_rfl),hScalar (hClock hq le_rfl),?_,?_⟩
    · exact hShift _ fun n i =>
        (sphereGradient_component_smooth (H.smooth j.degree j.component 4) i (hNorm n)).of_le (by decide)
    · refine (seedTrace_integral_smoothAt
        (E := fun p => dot3 (B p) (oddHarmonic (H.atMode j) p.2)) 2 ?_).div_const _
      intro n
      unfold dot3
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (hB n i k).mul
        ((oddEnergy_tensorWeight_smooth H j n i k).comp ((u,0),n.val) contDiffAt_snd)
    · exact hShift _ fun n i => (seedOddCurl_contDiffAt H j i n.val).of_le (by decide)
  · intro q hq
    have hq' : q ∈ P.U ×ˢ P.S := ⟨hq.1,hq.2.1⟩
    have hr : 0 < q.2 := hq.2.2
    have hDq : D.q = P.q := rfl
    have hDk : D.k = P.fields.k := rfl
    have hKq (n : Angle) : v (radialMap P.q q n.val) = q.2^2 • K (q,n.val) :=
      hMetric q hq n.val (hUnit n)
    have hBlock (n : Angle) : seedSphereBlock D v (q,n.val) = q.2^2 • B (q,n.val) := by
      have ht := P.traceScreenBlock_scale hχ hz K (v,0) hq' n.val (hKq n)
      change tangentBlock D v q n.val = _ at ht
      change (q.2^2)⁻¹ • tangentBlock D v q n.val = _
      rw [ht, smul_smul]
      congr 1
      field_simp [hr.ne']
    have hShear (T : Space3 → Mat3) (N : ℝ) :
        (∫ n : Angle, dot3 (seedSphereBlock D v (q,n.val)) (T n.val) ∂solid) / N =
          q.2^2 * shear T N q := by
      have hPoint (n : Angle) :
          dot3 (seedSphereBlock D v (q,n.val)) (T n.val) = q.2^2 * dot3 (B (q,n.val)) (T n.val) := by
        rw [hBlock]
        simpa only [one_smul,mul_one] using dot3_scale (q.2^2) 1 (B (q,n.val)) (T n.val)
      rw [integral_congr_ae (.of_forall hPoint),integral_const_mul,mul_div_assoc]
    have hMix (n : Angle) (i : Axis) :
        seedSphereShift D v i (q,n.val) = q.2^3 * mix i (q,n.val) := by
      unfold seedSphereShift tangentMix
      rw [hDq,hKq n,P.bondiRayTangent_eq,P.bondiScreen_eq hq',← one_smul ℝ (seedBondiRayTangent P.q (1,0) (q,n.val)),
        flatFaceMetricPair_scale]
      change -(q.2^2 * 1 * q.2 * _) = q.2^3 * (-_)
      ring
    have hShift (G : Vector3) :
        (∫ n : Angle, ∑ i : Axis, seedSphereShift D v i (q,n.val) * G i n.val ∂solid) /
          (q.2^2 * angular j) = q.2 * shiftRead G q := by
      have hPoint (n : Angle) :
          (∑ i : Axis, seedSphereShift D v i (q,n.val) * G i n.val) =
            q.2^3 * shift G (q,n.val) := by
        simp only [shift,hMix,Finset.mul_sum,mul_assoc]
      rw [integral_congr_ae (.of_forall hPoint),integral_const_mul]
      change q.2^3 * _ / (q.2^2 * angular j) = q.2 * (_ / angular j)
      rw [pow_succ, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne'), mul_div_assoc]
    have hRay (n : Angle) (a b : QuotientPoint) :
        metricPair (v (radialMap D.q q n.val)) (polarFrame D.q q n.val a 0)
          (polarFrame D.q q n.val b 0) = q.2^2 *
          metricPair (K (q,n.val)) (seedBondiRayTangent P.q a (q,n.val))
            (seedBondiRayTangent P.q b (q,n.val)) := by
      rw [hDq,hKq n,P.bondiRayTangent_eq,P.bondiRayTangent_eq]
      simpa only [one_smul,mul_one] using flatFaceMetricPair_scale (K (q,n.val))
        (seedBondiRayTangent P.q a (q,n.val)) (seedBondiRayTangent P.q b (q,n.val)) (q.2^2) 1 1
    have hLapsePoint (n : Angle) : seedRicciLapse D v (q,n.val) = q.2^2 * lapse (q,n.val) := by
      rw [seedRicciLapse,hRay,hDk]
      unfold lapse
      ring
    have hL : seedMasterReadLapse D H j v q = q.2^2 * L q := by
      change (∫ n : Angle, seedRicciLapse D v (q,n.val) * H.atMode j n.val ∂solid) =
        q.2^2 * (∫ n : Angle, lapse (q,n.val) * H.atMode j n.val ∂solid)
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun n => ?_)
      change seedRicciLapse D v (q,n.val) * H.atMode j n.val = q.2^2 * (lapse (q,n.val) * H.atMode j n.val)
      rw [hLapsePoint n, mul_assoc]
    refine ⟨hShear _ _, hShift (fun i n => sphereGradient (H.atMode j) n i), hL, ?_, ?_,
      hShift (fun i n => oddCurl (H.atMode j) n i)⟩
    · calc
        seedMasterReadClock D H j v q =
            readScalar H j (fun n => q.2^3 * clock (q,n) + (-D.V q * q.2^2) * lapse (q,n)) := by
          unfold seedMasterReadClock readScalar
          refine integral_congr_ae (.of_forall fun n => ?_)
          change seedRicciClock D v (q,n.val) * H.atMode j n.val =
            (q.2^3 * clock (q,n.val) + (-D.V q * q.2^2) * lapse (q,n.val)) * H.atMode j n.val
          congr 1
          rw [seedRicciClock,hRay,hLapsePoint n,hDk]
          unfold clock
          ring
        _ = _ := by
          have hLine (n : Space3) : ContinuousAt (fun n : Space3 => (q,n)) n :=
            (continuous_const.prodMk continuous_id).continuousAt
          rw [flatRicci_readScalar_linear H j (f := fun n => clock (q,n)) (g := fun n => lapse (q,n))
            (fun n => (hClock hq' hr.le n).continuousAt.comp (hLine n.val))
            (fun n => (hLapse hq' hr.le n).continuousAt.comp (hLine n.val)), hL]
          change q.2^3 * C q + (-D.V q * q.2^2) * L q = _
          ring
    · rw [seedMasterOddShear_read]
      exact hShear _ _

end QG.Scalar.Laboratory
