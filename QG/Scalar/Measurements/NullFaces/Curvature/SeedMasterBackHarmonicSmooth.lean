import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonic
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

/-! Smoothness of the reconstructed spacetime perturbation on patch rays. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex radialMap
  sphereGradient sphereHess crossMatrix oddCurl oddHarmonic)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private crossMatrix_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private seedOddCurl_apply from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem metric_partial_contDiff {Y : Function3} (hY : ContDiff ℝ ∞ Y) (i : Axis) :
    ContDiff ℝ ∞ (partialD Y i) :=
  (hY.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem metric_project_contDiffAt {n : Space3} (hn : n ≠ 0) (i k : Axis) :
    ContDiffAt ℝ ∞ (fun y => Project y i k) n := by
  have hC (i : Axis) : ContDiffAt ℝ ∞ (fun y : Space3 => y i) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  exact contDiffAt_const.sub (((hC i).mul (hC k)).div ((contDiffAt_norm ℝ hn).pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))

private theorem metric_gradient_contDiffAt {Y : Function3} (hY : ContDiff ℝ ∞ Y)
    {n : Space3} (hn : n ≠ 0) (i : Axis) :
    ContDiffAt ℝ ∞ (fun y => sphereGradient Y y i) n := by
  change ContDiffAt ℝ ∞ (fun y => ∑ k, Project y i k * partialD Y k y) n
  exact ContDiffAt.sum fun k _ => (metric_project_contDiffAt hn i k).mul
    (metric_partial_contDiff hY k).contDiffAt

private theorem metric_hess_contDiffAt {Y : Function3} (hY : ContDiff ℝ ∞ Y)
    {n : Space3} (hn : n ≠ 0) (i k : Axis) :
    ContDiffAt ℝ ∞ (fun y => sphereHess Y y i k) n := by
  let A (y : Space3) : Mat3 := Matrix.of fun i j => partialD (partialD Y i) j y
  have hPA (i k : Axis) : ContDiffAt ℝ ∞ (fun y => (Project y * A y) i k) n := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun j _ => (metric_project_contDiffAt hn i j).mul
      (metric_partial_contDiff (metric_partial_contDiff hY j) k).contDiffAt
  change ContDiffAt ℝ ∞ (fun y => TTproject y (A y) i k) n
  simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  have hPAP : ContDiffAt ℝ ∞ (fun y => (Project y * A y * Project y) i k) n := by
    change ContDiffAt ℝ ∞ (fun y => ∑ j, (Project y * A y) i j * Project y j k) n
    exact ContDiffAt.sum fun j _ => (hPA i j).mul (metric_project_contDiffAt hn j k)
  exact hPAP.sub (((ContDiffAt.sum fun j _ => hPA j j).div_const 2).mul
    (metric_project_contDiffAt hn i k))

private theorem metric_oddCurl_contDiffAt {Y : Function3} (hY : ContDiff ℝ ∞ Y)
    (n : Space3) (i : Axis) : ContDiffAt ℝ ∞ (fun y => oddCurl Y y i) n := by
  simp only [seedOddCurl_apply]
  exact ContDiffAt.sum fun k _ => (crossMatrix_smooth i k).contDiffAt.neg.mul
    (metric_partial_contDiff hY k).contDiffAt

private theorem metric_oddHarmonic_contDiffAt {Y : Function3} (hY : ContDiff ℝ ∞ Y)
    {n : Space3} (hn : n ≠ 0) (i k : Axis) :
    ContDiffAt ℝ ∞ (fun y => oddHarmonic Y y i k) n := by
  simp only [oddHarmonic, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.neg_apply]
  exact (ContDiffAt.sum fun j _ => (crossMatrix_smooth i j).contDiffAt.neg.mul
    (metric_hess_contDiffAt hY hn j k)).add
    (ContDiffAt.sum fun j _ => (crossMatrix_smooth k j).contDiffAt.neg.mul
      (metric_hess_contDiffAt hY hn j i))

private theorem metricShift_contDiffAt (v : SeedMasterAmplitude) (H : Harmonics) (j : ModeIndex)
    {a : QuotientPoint} (hM : ContDiffAt ℝ ∞ v.shift a) {n : Space3} (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (v.metricShift H j) (a,n) := by
  have hY : ContDiff ℝ ∞ (H.atMode j) := contDiff_infty.mpr (H.smooth j.degree j.component)
  have hCoef : ContDiffAt ℝ ∞ (fun p : FlatFaceRayPoint => p.1.2^2 * v.shift p.1) (a,n) :=
    (contDiffAt_fst.snd.pow 2).mul (hM.comp (a,n) contDiffAt_fst)
  apply contDiffAt_piLp' 2
  intro i
  by_cases h : j.type = .odd
  · simpa only [Function.comp_def, metricShift, ite_eq_left h, PiLp.smul_apply, smul_eq_mul] using
      hCoef.mul ((metric_oddCurl_contDiffAt hY n i).comp (a,n) contDiffAt_snd)
  · simpa only [Function.comp_def, metricShift, ite_eq_right h, PiLp.smul_apply, smul_eq_mul] using
      hCoef.mul ((metric_gradient_contDiffAt hY hn i).comp (a,n) contDiffAt_snd)

private theorem metricScreen_contDiffAt (v : SeedMasterAmplitude) (H : Harmonics) (j : ModeIndex)
    {a : QuotientPoint} (hS : ContDiffAt ℝ ∞ v.shear a) {n : Space3} (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (v.metricScreen H j) (a,n) := by
  let E : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hY : ContDiff ℝ ∞ (H.atMode j) := contDiff_infty.mpr (H.smooth j.degree j.component)
  have hShear := hS.comp (a,n) (f := Prod.fst) (contDiffAt_fst (F := Space3))
  apply E.comp_contDiffAt_iff.mp
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k => ?_
  change ContDiffAt ℝ ∞ (fun p : FlatFaceRayPoint => v.metricScreen H j p i k) (a,n)
  by_cases h : j.type = .odd
  · simpa only [Function.comp_def, metricScreen, ite_eq_left h, Matrix.smul_apply, smul_eq_mul] using
      hShear.mul ((metric_oddHarmonic_contDiffAt hY hn i k).comp (a,n) contDiffAt_snd)
  · simpa only [Function.comp_def, metricScreen, ite_eq_right h, Matrix.smul_apply, smul_eq_mul] using
      ((contDiffAt_const (c := (2 : ℝ))).mul hShear).mul ((metric_hess_contDiffAt hY hn i k).comp (a,n) contDiffAt_snd)

/-- Smooth amplitude germs reconstruct smooth metric and scalar germs
at every spacetime point on the corresponding patch sphere. -/
theorem metric_smoothAt (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) {n : Space3} (hn : ‖n‖ = 1)
    (hv : v.SmoothAt a) :
    let p := radialMap (P.realize hχ hz).q a n
    ContDiffAt ℝ ∞ (v.metric P H j).1 p ∧ ContDiffAt ℝ ∞ (v.metric P H j).2 p := by
  have hn₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  obtain ⟨hS,hψ,hM,hL,hW⟩ := hv
  have hY : ContDiff ℝ ∞ (H.atMode j) := contDiff_infty.mpr (H.smooth j.degree j.component)
  have hSphere : ContDiffAt ℝ ∞ (fun p : FlatFaceRayPoint => H.atMode j p.2) (a,n) :=
    hY.contDiffAt.comp (a,n) contDiffAt_snd
  exact seedMasterBackMetric_smoothAt P ⟨ha.1,ha.2.1⟩ ha.2.2 hn
    ((hL.comp (a,n) contDiffAt_fst).mul hSphere)
    ((hW.comp (a,n) contDiffAt_fst).mul hSphere)
    ((hψ.comp (a,n) contDiffAt_fst).mul hSphere)
    (v.metricShift_contDiffAt H j hM hn₀) (v.metricScreen_contDiffAt H j hS hn₀)

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
