import QG.Scalar.Measurements.Stations.Optics.StationLaunchParseval

/-! The scalar angular density of the launch curl is jointly continuous. -/

noncomputable section

open Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Canonical.Null (Diamond)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private launchParseval_row_smooth launchParseval_rowDeriv launchParseval_angularField
  launchParseval_curl_integral from QG.Scalar.Measurements.Stations.Optics.StationLaunchParseval
open private crossMatrix_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private angular_curl_adjoint from QG.Scalar.Measurements.NullFaces.Flux.FaceAngularCurl

set_option autoImplicit false
set_option maxHeartbeats 2500000

attribute [local instance] launchParsevalFiniteSolid

private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {d : ℝ}

private theorem launchSeries_joint_div {V : Axis → FlatFaceRayPoint → ℝ} {p : FlatFaceRayPoint}
    (hV : ∀ i, ContDiffAt ℝ 1 (V i) p) :
    ContinuousAt (fun q : FlatFaceRayPoint => flatFaceSphereDiv (fun i n => V i (q.1,n)) q.2) p := by
  have hCoord (i : Axis) : ContDiffAt ℝ 0 (fun q : FlatFaceRayPoint => q.2 i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p contDiffAt_snd
  have hPartial (i j : Axis) : ContDiffAt ℝ 0
      (fun q : FlatFaceRayPoint => partialD (fun n => V i (q.1,n)) j q.2) p := by
    have h' : ContDiffAt ℝ 1
        (Function.uncurry (fun (q : FlatFaceRayPoint) (y : Space3) => V i (q.1,y))) (p,p.2) :=
      (hV i).comp (f := fun q : FlatFaceRayPoint × Space3 => (q.1.1,q.2))
        (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (ContDiffAt.fderiv (f := fun (q : FlatFaceRayPoint) (y : Space3) => V i (q.1,y))
      (g := Prod.snd) (m := 0) h' contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const
  have hDiv : ContDiffAt ℝ 0
      (fun q : FlatFaceRayPoint => flatFaceSphereDiv (fun i n => V i (q.1,n)) q.2) p := by
    unfold flatFaceSphereDiv flatFaceSpherePartial
    exact (ContDiffAt.sum fun i _ => (hPartial i i).sub ((hCoord i).mul
      (ContDiffAt.sum fun j _ => (hCoord j).mul (hPartial i j)))).sub
      (contDiffAt_const.mul (ContDiffAt.sum fun i _ => (hCoord i).mul ((hV i).of_le (by simp))))
  exact hDiv.continuousAt

private theorem launchSeries_normalized_bound {G Y : Angle → ℝ} (hY : Continuous Y)
    {M : ℝ} (hG : ∀ n, ‖G n‖ ≤ M) (hNorm : (∫ n, Y n * Y n ∂solid) = 1) :
    ‖∫ n, G n * Y n ∂solid‖ ≤ solid.real univ * M^2 + 1 := by
  have hInt : Integrable (fun n => Y n * Y n) solid :=
    (hY.mul hY).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (norm_integral_le_of_norm_le ((integrable_const (M^2)).add hInt) ?_).trans_eq ?_
  · refine ae_of_all _ fun n => ?_
    change ‖G n * Y n‖ ≤ M^2 + Y n * Y n
    rw [norm_mul,Real.norm_eq_abs (Y n)]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hG n) 2,
      sq_nonneg (‖G n‖ - |Y n|),sq_abs (Y n),sq_nonneg (Y n),sq_nonneg M]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hInt,integral_const,smul_eq_mul,hNorm]

private def launchSeries_current (D : Diamond e d z) (h : Metric4)
    (j : Axis) (p : FlatFaceRayPoint) : ℝ :=
  ∑ i : Axis, launchParseval_angularField D h p.1 p.2 i * crossMatrix p.2 i j

private def launchSeries_density (D : Diamond e d z) (h : Metric4) (p : FlatFaceRayPoint) : ℝ :=
  flatFaceSphereDiv (fun j n => launchSeries_current D h j (p.1,n)) p.2

private theorem launchSeries_current_smooth (D : Diamond e d z) {h : Metric4} {p : FlatFaceRayPoint}
    (hp : p.1 ∈ D.patch) (hh : ContDiffAt ℝ 2 h (radialMap D.q p.1 p.2)) (j : Axis) :
    ContDiffAt ℝ 1 (launchSeries_current D h j) p := by
  have hRow (v s : QuotientPoint) (i : Axis) :
      ContDiffAt ℝ 1 (fun q : FlatFaceRayPoint => launchParseval_rowDeriv D h v s q.1 q.2 i) p :=
    ((launchParseval_row_smooth D hp hh v i).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const
  unfold launchSeries_current
  apply ContDiffAt.sum
  intro i _
  exact ((hRow (1,0) (0,1) i).sub (hRow (0,1) (1,0) i)).mul
    (((crossMatrix_smooth i j).of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffAt.comp p contDiffAt_snd)

private theorem launchSeries_density_read (D : Diamond e d z) {h : Metric4} {a : QuotientPoint}
    (ha : a ∈ D.patch) (hh : ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 h (radialMap D.q a n))
    {Y : Function3} (hY : ContDiff ℝ ∞ Y) :
    stationLaunchCurl D Y h a = ∫ n : Angle, launchSeries_density D h (a,n.val) * Y n.val ∂solid := by
  let V (j : Axis) (n : Space3) := launchSeries_current D h j (a,n)
  have hV (i : Axis) (n : Angle) : ContDiffAt ℝ 1 (V i) n.val :=
    (launchSeries_current_smooth D (p := (a,n.val)) ha
      (hh _ (mem_sphere_zero_iff_norm.mp n.property)) i).comp n.val
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨U,hU,hSphere,hVOn⟩ := faceAngular_neighbourhood 1 hV
  rw [launchParseval_curl_integral D ha hh hY]
  change _ = ∫ n : Angle, flatFaceSphereDiv V n.val * Y n.val ∂solid
  rw [flatFaceSphereDiv_adjoint hU hSphere hVOn (hY.of_le (by simp)).contDiffOn,← integral_neg]
  exact integral_congr_ae (.of_forall fun n =>
    (angular_curl_adjoint n (launchParseval_angularField D h a n.val) Y).symm)

/-- The curl against any single normalized scalar harmonic is bounded on
one compact subset of the patch by the same constant for all degrees. -/
theorem stationLaunchSeries_curl_bound (D : Diamond e d z) {h : Metric4} {K : Set QuotientPoint}
    (hK : IsCompact K) (hPatch : K ⊆ D.patch)
    (hh : ∀ a ∈ K, ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 2 h (radialMap D.q a n)) :
    ∃ M ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : ModeIndex,
      ‖stationLaunchCurl D (modes.atMode j) h a‖ ≤ M := by
  have hG : ContinuousOn (launchSeries_density D h) (K ×ˢ sphere (0 : Space3) 1) := by
    intro p hp
    exact (launchSeries_joint_div (fun i => launchSeries_current_smooth D (hPatch hp.1)
      (hh _ hp.1 _ (mem_sphere_zero_iff_norm.mp hp.2)) i)).continuousWithinAt
  obtain ⟨L,hL⟩ := (hK.prod (isCompact_sphere (0 : Space3) 1)).exists_bound_of_continuousOn hG
  let M := max 0 L
  refine ⟨solid.real univ * M^2 + 1,
    add_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg M)) zero_le_one,?_⟩
  intro a ha j
  let Y (n : Angle) := modes.atMode j n.val
  have hY : ContDiff ℝ ∞ (modes.atMode j) := contDiff_infty.mpr (modes.smooth j.degree j.component)
  have hYc : Continuous Y := hY.continuous.comp continuous_subtype_val
  have hNorm : (∫ n : Angle, Y n * Y n ∂solid) = 1 :=
    (modes.orthogonal j.degree j.degree j.component j.component).trans (ite_eq_left ⟨rfl,rfl⟩)
  rw [launchSeries_density_read D (hPatch ha) (hh _ ha) hY]
  exact launchSeries_normalized_bound hYc
    (fun n => (hL (a,n.val) ⟨ha,n.property⟩).trans (le_max_right _ _)) hNorm

end QG.Scalar.Measurements.Stations
