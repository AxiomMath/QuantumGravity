import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesis
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjection
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjectionShear

/-! The six physical projections commute with the finite Cartesian sum.
Angular integrability is established before commuting the sum. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex radialMap
  readScalar angular sphereGradient sphereHess oddCurl)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private metricPair_sum tangentBlock_sum from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesis
open private SeedMasterAmplitude.metric_gradient_contDiffAt
  SeedMasterAmplitude.metric_hess_contDiffAt SeedMasterAmplitude.metric_oddCurl_contDiffAt
  SeedMasterAmplitude.metric_oddHarmonic_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicSmooth

namespace SeedMasterAmplitudeFamily

set_option autoImplicit false
set_option maxHeartbeats 1200000

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

private theorem angle_continuous (f : Space3 → ℝ)
    (h : ∀ n : Space3, n ≠ 0 → ContDiffAt ℝ ∞ f n) :
    Continuous (fun n : Angle => f n.val) := by
  refine continuous_iff_continuousAt.mpr fun n => ?_
  have hn := mem_sphere_zero_iff_norm.mp n.property
  exact (h n.val (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))).continuousAt.comp
    continuous_subtype_val.continuousAt

private theorem harmonic_continuous (H : Harmonics) (j : ModeIndex) :
    Continuous (fun n : Angle => H.atMode j n.val) :=
  (H.smooth j.degree j.component 0).continuous.comp continuous_subtype_val

private theorem scalar_sum (H : Harmonics) (k : ModeIndex) (I : Finset ModeIndex)
    (F : ModeIndex → Space3 → ℝ) (a : ModeIndex → ℝ)
    (h : ∀ j, ∀ n : Angle, F j n.val = a j * H.atMode j n.val) :
    readScalar H k (fun n => ∑ j ∈ I, F j n) = ∑ j ∈ I, readScalar H k (F j) := by
  simp only [readScalar, Finset.sum_mul]
  apply integral_finsetSum
  intro j _
  simp_rw [h j]
  exact ((continuous_const.mul (harmonic_continuous H j)).mul
    (harmonic_continuous H k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem sum_scalar (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) (k : ModeIndex) {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let v (j) := (U.amplitude j).metric P H j
    seedMasterReadScalar D H k (U.physical H).2 p =
      ∑ j ∈ U.modes, seedMasterReadScalar D H k (v j).2 p ∧
    seedMasterReadLapse D H k (U.physical H).1 p =
      ∑ j ∈ U.modes, seedMasterReadLapse D H k (v j).1 p ∧
    seedMasterReadClock D H k (U.physical H).1 p =
      ∑ j ∈ U.modes, seedMasterReadClock D H k (v j).1 p := by
  intro D v
  have h (j : ModeIndex) (n : Angle) := (U.amplitude j).metric_reads P hχ hz H j hp
    (mem_sphere_zero_iff_norm.mp n.property)
  refine ⟨?_,?_,?_⟩
  · simp only [physical, Prod.snd_sum, seedMasterReadScalar, seedSphereScalar, Finset.sum_apply]
    exact scalar_sum H k U.modes (fun j n => (v j).2 (radialMap D.q p n))
      (fun j => (U.amplitude j).scalar p) fun j n => (h j n).1
  · simp only [physical, Prod.fst_sum, seedMasterReadLapse, seedRicciLapse, metricPair_sum,
      ← Finset.sum_neg_distrib, Finset.sum_div]
    exact scalar_sum H k U.modes (fun j n => seedRicciLapse D (v j).1 (p,n))
      (fun j => (U.amplitude j).lapse p) fun j n => (h j n).2.2.1
  · simp only [physical, Prod.fst_sum, seedMasterReadClock, seedRicciClock, seedRicciLapse,
      metricPair_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    exact scalar_sum H k U.modes (fun j n => seedRicciClock D (v j).1 (p,n))
      (fun j => (U.amplitude j).clock p) fun j n => (h j n).2.2.2.1

private theorem sum_shift (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) (k : ModeIndex) {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch)
    (F : Space3 → Space3) (hF : ∀ i : Axis, Continuous (fun n : Angle => F n.val i)) :
    let D := P.realize hχ hz
    let read (v : Metric4) := (∫ n : Angle, ∑ i, seedSphereShift D v i (p,n.val) *
      F n.val i ∂solid) / (p.2^2 * angular k)
    read (U.physical H).1 = ∑ j ∈ U.modes, read ((U.amplitude j).metric P H j).1 := by
  intro D read
  let M (j : ModeIndex) := ((U.amplitude j).metric P H j).1
  have hsum (n : Angle) :
      (∑ i, seedSphereShift D (U.physical H).1 i (p,n.val) * F n.val i) =
        ∑ j ∈ U.modes, ∑ i, seedSphereShift D (M j) i (p,n.val) * F n.val i := by
    simp only [physical, Prod.fst_sum, seedSphereShift, Canonical.Null.tangentMix,
      metricPair_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_comm
  unfold read
  rw [integral_congr_ae (.of_forall hsum), integral_finsetSum, Finset.sum_div]
  intro j _
  have hY : ContDiff ℝ ∞ (H.atMode j) := contDiff_infty.mpr (H.smooth j.degree j.component)
  have h (n : Angle) := ((U.amplitude j).metric_reads P hχ hz H j hp
    (mem_sphere_zero_iff_norm.mp n.property)).2.2.2.2.1
  have hc (i : Axis) : Continuous (fun n : Angle => seedSphereShift D (M j) i (p,n.val)) := by
    simp only [D,M,h,SeedMasterAmplitude.metricShift,PiLp.smul_apply,smul_eq_mul]
    apply continuous_const.mul
    by_cases ho : j.type = .odd
    · simp only [ite_eq_left ho]
      exact angle_continuous _ fun n _ => SeedMasterAmplitude.metric_oddCurl_contDiffAt hY n i
    · simp only [ite_eq_right ho]
      exact angle_continuous _ fun _ hn => SeedMasterAmplitude.metric_gradient_contDiffAt hY hn i
  exact (continuous_finsetSum _ fun i _ => (hc i).mul (hF i)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem dot_sum (I : Finset ModeIndex) (F : ModeIndex → Mat3) (B : Mat3) :
    dot3 (∑ j ∈ I, F j) B = ∑ j ∈ I, dot3 (F j) B := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [dot3]
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,← ih]
    simp only [dot3,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

private theorem sum_shear (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) (k : ModeIndex) {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    seedMasterReadShear D H k (U.physical H).1 p =
      ∑ j ∈ U.modes, seedMasterReadShear D H k ((U.amplitude j).metric P H j).1 p := by
  intro D
  let M (j : ModeIndex) := ((U.amplitude j).metric P H j).1
  have hsum (n : Angle) :
      dot3 (seedSphereBlock D (U.physical H).1 (p,n.val)) (sphereHess (H.atMode k) n.val) =
        ∑ j ∈ U.modes, dot3 (seedSphereBlock D (M j) (p,n.val)) (sphereHess (H.atMode k) n.val) := by
    simp only [physical, Prod.fst_sum, seedSphereBlock, tangentBlock_sum, Finset.smul_sum, dot_sum, M]
  unfold seedMasterReadShear
  rw [integral_congr_ae (.of_forall hsum), integral_finsetSum, Finset.sum_div]
  intro j _
  have hY : ContDiff ℝ ∞ (H.atMode j) := contDiff_infty.mpr (H.smooth j.degree j.component)
  have hZ : ContDiff ℝ ∞ (H.atMode k) := contDiff_infty.mpr (H.smooth k.degree k.component)
  have h (n : Angle) := ((U.amplitude j).metric_reads P hχ hz H j hp
    (mem_sphere_zero_iff_norm.mp n.property)).2.2.2.2.2.1
  have hc (i l : Axis) :
      Continuous (fun n : Angle => seedSphereBlock D (M j) (p,n.val) i l) := by
    simp only [D,M,h,SeedMasterAmplitude.metricScreen]
    by_cases ho : j.type = .odd
    · simp only [ite_eq_left ho,Matrix.smul_apply,smul_eq_mul]
      exact continuous_const.mul (angle_continuous _ fun _ hn =>
        SeedMasterAmplitude.metric_oddHarmonic_contDiffAt hY hn i l)
    · simp only [ite_eq_right ho,Matrix.smul_apply,smul_eq_mul]
      exact continuous_const.mul (angle_continuous _ fun _ hn =>
        SeedMasterAmplitude.metric_hess_contDiffAt hY hn i l)
  have hd (i l : Axis) : Continuous (fun n : Angle => sphereHess (H.atMode k) n.val i l) :=
    angle_continuous _ fun _ hn => SeedMasterAmplitude.metric_hess_contDiffAt hZ hn i l
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
    (hc i l).mul (hd i l)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem sum_vector (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) (k : ModeIndex) {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    seedMasterReadShift D H k (U.physical H).1 p =
      (∑ j ∈ U.modes, seedMasterReadShift D H k ((U.amplitude j).metric P H j).1 p) ∧
    seedMasterReadOddShift D H k (U.physical H).1 p =
      ∑ j ∈ U.modes, seedMasterReadOddShift D H k ((U.amplitude j).metric P H j).1 p := by
  have hY : ContDiff ℝ ∞ (H.atMode k) := contDiff_infty.mpr (H.smooth k.degree k.component)
  exact ⟨U.sum_shift H k hp (sphereGradient (H.atMode k)) (fun i =>
    angle_continuous _ fun _ hn => SeedMasterAmplitude.metric_gradient_contDiffAt hY hn i),
    U.sum_shift H k hp (oddCurl (H.atMode k)) (fun i =>
      angle_continuous _ fun n _ => SeedMasterAmplitude.metric_oddCurl_contDiffAt hY n i)⟩

end SeedMasterAmplitudeFamily

end QG.Scalar.Measurements.Stations
