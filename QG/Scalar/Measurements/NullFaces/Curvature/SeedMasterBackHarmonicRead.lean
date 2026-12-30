import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonic
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

/-! Bondi gauge and unprojected reads of a reconstructed physical harmonic. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Barriers
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex radialMap
  polarFrame sphereGradient oddCurl)
open QG.Canonical.Null (Bondi tangentMix tangentBlock)
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private seedMaster_test from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
open private seedOddCurl_tangent from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular
open private project_transpose project_as_rank_one normal_dot_normal
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem metric_sphereGradient_normal (Y : Function3) {n : Space3} (hn : ‖n‖ = 1) :
    (∑ i : Axis, n i * sphereGradient Y n i) = 0 := by
  let N : Axis → ℝ := fun i => n i
  have hP : N ᵥ* Project n = 0 := by
    rw [← Matrix.mulVec_transpose, project_transpose n hn, project_as_rank_one n hn,
      Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, normal_dot_normal n hn]
    simp [N]
  change N ⬝ᵥ (Project n *ᵥ fun i => partialD Y i n) = 0
  rw [dotProduct_mulVec, hP, zero_dotProduct]

private theorem metricShift_tangent (v : SeedMasterAmplitude) (H : Harmonics) (j : ModeIndex)
    (a : QuotientPoint) {n : Space3} (hn : ‖n‖ = 1) :
    ⟪v.metricShift H j (a,n),n⟫_ℝ = 0 := by
  have hInner (Z : Space3) : ⟪Z,n⟫_ℝ = ∑ i : Axis, n i * Z i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  rw [metricShift, real_inner_smul_left, hInner]
  by_cases h : j.type = .odd
  · rw [ite_eq_left h, seedOddCurl_tangent _ hn, mul_zero]
  · rw [ite_eq_right h, metric_sphereGradient_normal _ hn, mul_zero]

private theorem metricScreen_properties (v : SeedMasterAmplitude) (H : Harmonics) (j : ModeIndex)
    (a : QuotientPoint) {n : Space3} (hn : ‖n‖ = 1) :
    let B := v.metricScreen H j (a,n)
    B.IsSymm ∧ B *ᵥ (fun i => n i) = 0 ∧ B.trace = 0 := by
  have hScale (t : ℝ) (A : Mat3) (hs : Aᵀ = A) (hT : TTproject n A = A) :
      (t • A).IsSymm ∧ (t • A) *ᵥ (fun i => n i) = 0 ∧ (t • A).trace = 0 := by
    refine ⟨?_,?_,?_⟩
    · change (t • A)ᵀ = t • A
      rw [transpose_smul, hs]
    · rw [Matrix.smul_mulVec, ← hT, ttproject_mul_normal _ hn, smul_zero]
    · rw [Matrix.trace_smul, ← hT, ttproject_trace _ hn, smul_zero]
  obtain ⟨⟨hS,hST⟩,⟨hA,hAT⟩⟩ := seedMaster_test H j hn
  by_cases h : j.type = .odd
  · simpa only [metricScreen, ite_eq_left h] using hScale (v.shear a) _ hA hAT
  · simpa only [metricScreen, ite_eq_right h] using hScale (2 * v.shear a) _ hS hST

/-- The full bilinear perturbation in the original Bondi polar frame. -/
theorem metric_frame (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) {n : Space3} (hn : ‖n‖ = 1)
    (u w : QuotientPoint) (m l : Space3) :
    let D := P.realize hχ hz
    let p := radialMap D.q a n
    let f := H.atMode j n
    let M := v.metricShift H j (a,n)
    let B := v.metricScreen H j (a,n)
    metricPair ((v.metric P H j).1 p) (polarFrame D.q a n u m) (polarFrame D.q a n w l) =
      -D.k a * ((D.V a/a.2*(v.lapse a*f)+(v.clock a*f)/a.2)*u.1*w.1 +
        (v.lapse a*f)*(u.1*w.2+u.2*w.1)) -
        u.1*⟪M,l⟫_ℝ-w.1*⟪M,m⟫_ℝ +
        a.2^2*(∑ i : Axis, ∑ k : Axis, m i*B i k*l k) := by
  have hB := v.metricScreen_properties H j a hn
  exact seedMasterBackMetric_frame P _ _ _ _ _ ⟨ha.1,ha.2.1⟩ ha.2.2 hn
    (v.metricShift_tangent H j a hn) hB.1 hB.2.1 u w m l

/-- Pointwise physical reads, including both radial gauge rows. -/
theorem metric_reads (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) {n : Space3} (hn : ‖n‖ = 1) :
    let D := P.realize hχ hz
    let p := radialMap D.q a n
    let F := v.metric P H j
    F.2 p = v.scalar a * H.atMode j n ∧ (F.1 p).IsSymm ∧
      seedRicciLapse D F.1 (a,n) = v.lapse a * H.atMode j n ∧
      seedRicciClock D F.1 (a,n) = v.clock a * H.atMode j n ∧
      (∀ i : Axis, seedSphereShift D F.1 i (a,n) = v.metricShift H j (a,n) i) ∧
      seedSphereBlock D F.1 (a,n) = v.metricScreen H j (a,n) ∧
      metricPair (F.1 p) (polarFrame D.q a n (0,1) 0) (polarFrame D.q a n (0,1) 0) = 0 ∧
      ∀ i : Axis, tangentMix D F.1 a n (0,1) i = 0 := by
  have hB := v.metricScreen_properties H j a hn
  exact seedMasterBackMetric_reads P hχ hz _ _ _ _ _ ha hn
    (v.metricShift_tangent H j a hn) hB.1 hB.2.1

theorem metric_bondi (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex) :
    Bondi (P.realize hχ hz) (v.metric P H j).1 := by
  intro a ha n hn
  obtain ⟨_,_,_,_,_,hRead,hrr,hrA⟩ := v.metric_reads P hχ hz H j ha hn
  have hTr := (v.metricScreen_properties H j a hn).2.2
  have hBlock := congrArg Matrix.trace hRead
  simp only [seedSphereBlock, Matrix.trace_smul, smul_eq_mul, hTr] at hBlock
  exact ⟨hrr,hrA,(mul_eq_zero.mp hBlock).resolve_left
    (inv_ne_zero (pow_ne_zero _ (ne_of_gt ha.2.2)))⟩

theorem metric_symmetric (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) {n : Space3} (hn : ‖n‖ = 1) :
    ((v.metric P H j).1 (radialMap (P.realize hχ hz).q a n)).IsSymm :=
  (v.metric_reads P hχ hz H j ha hn).2.1

theorem metric_zero (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) {n : Space3} (hn : ‖n‖ = 1)
    (hS : v.shear a = 0) (hψ : v.scalar a = 0) (hM : v.shift a = 0)
    (hL : v.lapse a = 0) (hW : v.clock a = 0) :
    let p := radialMap (P.realize hχ hz).q a n
    (v.metric P H j).1 p = 0 ∧ (v.metric P H j).2 p = 0 := by
  intro p
  have hQ : P.bondiReadPoint p = (a,n) := P.bondiReadPoint_eq ⟨ha.1,ha.2.1⟩ ha.2.2 hn
  unfold metric
  apply seedMasterBackMetric_zero <;> rw [hQ] <;>
    simp [metricShift,metricScreen,hS,hψ,hM,hL,hW]

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
