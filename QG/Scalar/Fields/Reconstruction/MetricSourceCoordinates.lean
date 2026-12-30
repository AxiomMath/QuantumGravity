import QG.Scalar.Fields.Reconstruction.SourcedVariation
import QG.Scalar.Fields.Reconstruction.CompactFibreL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Smooth compact spacetime sources in the strong scalar jet norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry QG.Approximation QG.Scalar.Geometry.Dirichlet

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def fibreTest {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hS : HasLocallyCompactFibres f) (p : P) : Test :=
  (show HasCompactSupport (fun r => f (p,r)) from by
    obtain ⟨V, _, hp, K, hK, hz⟩ := hS p
    exact HasCompactSupport.intro hK (hz p hp)).toSchwartzMap
    (hf.comp (contDiff_const.prodMk contDiff_id))

private def spatialFibreD (i : Axis) (f : P × Space3 → ℝ) (u : P × Space3) : ℝ :=
  fderiv ℝ f u (0, axis i)

private theorem spatialFibreD_smooth {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Axis) : ContDiff ℝ ∞ (spatialFibreD i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem HasLocallyCompactFibres.spatialD {f : P × Space3 → ℝ}
    (hS : HasLocallyCompactFibres f) (i : Axis) :
    HasLocallyCompactFibres (spatialFibreD i f) := by
  intro p
  obtain ⟨V, hV, hp, K, hK, hz⟩ := hS p
  refine ⟨V, hV, hp, K, hK, fun q hq r hr => ?_⟩
  have he : f =ᶠ[𝓝 (q,r)] 0 :=
    Filter.mem_of_superset ((hV.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hq, hr⟩)
      (fun z hz' => hz z.1 hz'.1 z.2 hz'.2)
  rw [spatialFibreD, he.fderiv_eq (𝕜 := ℝ), fderiv_zero]
  rfl

private theorem testD_fibreTest {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hS : HasLocallyCompactFibres f) (i : Axis) (p : P) :
    testD i (fibreTest hf hS p) =
      fibreTest (spatialFibreD_smooth hf i) (hS.spatialD i) p := by
  ext r
  rw [show testD i (fibreTest hf hS p) r =
    fderiv ℝ (fun r => f (p,r)) r (axis i) from SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _]
  have hd :
      HasFDerivAt (fun r : Space3 => f (p,r))
        ((fderiv ℝ f (p,r)).comp (ContinuousLinearMap.inr ℝ P Space3)) r :=
    ((hf.differentiable (by simp) (p,r)).hasFDerivAt.comp r
      ((hasFDerivAt_const p r).prodMk (hasFDerivAt_id r)))
  rw [hd.fderiv]
  rfl

private theorem contDiff_scalarL2_fibreTest [FiniteDimensional ℝ P]
    {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hS : HasLocallyCompactFibres f) :
    ContDiff ℝ ∞ (fun p => scalarL2 (fibreTest hf hS p)) := by
  have h : (fun p => scalarL2 (fibreTest hf hS p)) = fibreL2 f := by
    funext p
    apply Lp.ext
    exact ((fibreTest hf hS p).coeFn_toLp 2 volume).trans
      (fibreL2_ae hf.continuous hS p).symm
  rw [h]
  exact contDiff_fibreL2 hf hS

private theorem contDiff_scalarL2_testDerivatives [FiniteDimensional ℝ P]
    {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hS : HasLocallyCompactFibres f)
    (a : List Axis) :
    ContDiff ℝ ∞ (fun p => scalarL2 (testDerivatives a (fibreTest hf hS p))) := by
  induction a generalizing f with
  | nil => exact contDiff_scalarL2_fibreTest hf hS
  | cons i a ih =>
    change ContDiff ℝ ∞ (fun p => scalarL2 (testD i (testDerivatives a (fibreTest hf hS p))))
    simp_rw [← testD_commutes i a, testD_fibreTest hf hS i]
    exact ih (spatialFibreD_smooth hf i) (hS.spatialD i)

private theorem contDiff_includeScalar_fibreTest [FiniteDimensional ℝ P]
    {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (hS : HasLocallyCompactFibres f) :
    ContDiff ℝ ∞ (fun p => includeScalar 2 (fibreTest hf hS p)) := by
  have hj : ContDiff ℝ ∞ (fun p => scalarJets 2 (fibreTest hf hS p)) := by
    apply (contDiff_piLp 2).mpr
    intro a
    apply (contDiff_piLp 2).mpr
    rintro ⟨i,j⟩
    change ContDiff ℝ ∞
      (fun p => scalarL2 ((if j = 0 then testD i else 0)
        (testDerivatives (List.ofFn a.2) (fibreTest hf hS p))))
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      exact contDiff_scalarL2_testDerivatives hf hS (i :: List.ofFn a.2)
    · simp only [hj, ite_false, _root_.zero_apply, map_zero]
      exact contDiff_const
  have h := (scalarSpace 2).orthogonalProjectionOnto.contDiff.comp hj
  have he : (scalarSpace 2).orthogonalProjectionOnto ∘ (fun p => scalarJets 2 (fibreTest hf hS p)) =
      (fun p => includeScalar 2 (fibreTest hf hS p)) := by
    funext p
    exact (scalarSpace 2).orthogonalProjectionOnto_mem_subspace_eq_self
      (includeScalar 2 (fibreTest hf hS p))
  rwa [he] at h

private def translatedMetricEntry (m : Metric4) (i j : Index)
    (q : (ℝ × Space3) × Space3) : ℝ :=
  m (q.1.1, q.2 + q.1.2) i j

open scoped Matrix.Norms.Frobenius in
private theorem translatedMetricEntry_smooth {m : Metric4} (hm : MetricSource m) (i j : Index) :
    ContDiff ℝ ∞ (translatedMetricEntry m i j) := by
  let eval : Tensor →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g => g i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have h : ContDiff ℝ ∞ m := contDiff_infty.mpr hm.2.1
  exact eval.contDiff.comp (h.comp
    (contDiff_fst.fst.prodMk (contDiff_snd.add contDiff_fst.snd)))

private theorem translatedMetricEntry_support {m : Metric4} (hm : MetricSource m)
    (i j : Index) : HasLocallyCompactFibres (translatedMetricEntry m i j) := by
  obtain ⟨M, hM⟩ := hm.1.bddAbove_image continuous_snd.norm.continuousOn
  intro p
  let V := Metric.ball p 1
  let K := Metric.closedBall (0 : Space3) (M + ‖p.2‖ + 1)
  refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, K,
    isCompact_closedBall _ _, fun q hq r hr => ?_⟩
  by_contra hn
  have hqM : ‖r + q.2‖ ≤ M := hM ⟨(q.1,r + q.2), subset_tsupport m (by
    intro hz
    exact hn (by simp [translatedMetricEntry, hz])), rfl⟩
  have hdist : ‖q.2 - p.2‖ < 1 := (norm_snd_le (q-p)).trans_lt (by
    simpa only [V, Metric.mem_ball, dist_eq_norm] using hq)
  have hq' : ‖q.2‖ ≤ ‖p.2‖ + 1 := by
    have := norm_sub_le (q.2 - p.2) (-p.2)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    linarith
  apply hr
  change r ∈ Metric.closedBall (0 : Space3) (M + ‖p.2‖ + 1)
  rw [Metric.mem_closedBall, dist_zero_right]
  have ht := norm_sub_le (r + q.2) q.2
  rw [add_sub_cancel_right] at ht
  linarith

private def translatedSourceTests {m : Metric4} (hm : MetricSource m)
    (z : ℝ × Space3) (i j : Index) : Test :=
  fibreTest (translatedMetricEntry_smooth hm i j) (translatedMetricEntry_support hm i j) z

/-- The order-two source slice of a compact smooth symmetric spacetime
tensor. -/
def strongMetricSource {m : Metric4} (hm : MetricSource m) (t : ℝ) : MetricSourceCoordinates :=
  fun i j => includeScalar 2 (translatedSourceTests hm (t,0) i j)

theorem strongMetricSource_value {m : Metric4} (hm : MetricSource m) (t : ℝ) (r : Space3) :
    metricSourceValue (strongMetricSource hm t) r = m (t,r) := by
  ext i j
  change scalarValue r (includeScalar 2 (translatedSourceTests hm (t,0) i j)) = _
  rw [scalarValue_test]
  change m (t,r + 0) i j = _
  rw [add_zero]

/-- Time slices and spatial translations of a compact smooth source vary
jointly smoothly in the strong metric-source coordinates. -/
theorem strongMetricSource_translated_smooth {m : Metric4} (hm : MetricSource m) :
    ContDiff ℝ ∞ (fun z : ℝ × Space3 => metricSourceShift z.2 (strongMetricSource hm z.1)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have he (z : ℝ × Space3) : metricSourceShift z.2 (strongMetricSource hm z.1) i j =
      includeScalar 2 (translatedSourceTests hm z i j) := by
    change scalarShift z.2 (includeScalar 2 (translatedSourceTests hm (z.1,0) i j)) = _
    rw [scalarShift_test]
    congr 1
    ext r
    rw [shiftTest_apply]
    change m (z.1,(r + z.2) + 0) i j = m (z.1,r + z.2) i j
    rw [add_zero]
  simpa only [he, translatedSourceTests] using
    (contDiff_includeScalar_fibreTest (translatedMetricEntry_smooth hm i j)
      (translatedMetricEntry_support hm i j))

theorem strongMetricSource_smooth {m : Metric4} (hm : MetricSource m) :
    ContDiff ℝ ∞ (strongMetricSource hm) := by
  have he (t : ℝ) : metricSourceShift 0 (strongMetricSource hm t) = strongMetricSource hm t := by
    funext i j
    change scalarShift 0 (includeScalar 2 (translatedSourceTests hm (t,0) i j)) = _
    rw [scalarShift_test]
    congr 1
    ext r
    rw [shiftTest_apply, add_zero]
  have h := (strongMetricSource_translated_smooth hm).comp
    (contDiff_id.prodMk (contDiff_const (c := (0 : Space3))))
  simpa only [Function.comp_def, id_eq, he] using h

theorem strongMetricSource_norm_bounded {m : Metric4} (hm : MetricSource m) :
    ∃ C > 0, ∀ t, ‖strongMetricSource hm t‖ ≤ C := by
  let K := Prod.fst '' tsupport m
  have hK : IsCompact K := hm.1.image continuous_fst
  obtain ⟨C, hC⟩ := hK.bddAbove_image (strongMetricSource_smooth hm).continuous.norm.continuousOn
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun t => ?_⟩
  by_cases ht : t ∈ K
  · exact (hC (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  · have hz : strongMetricSource hm t = 0 := by
      funext i j
      have htest : translatedSourceTests hm (t,0) i j = 0 := by
        ext r
        change m (t,r + 0) i j = 0
        have hs : m (t,r + 0) = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => ht ⟨(t,r + 0), h, rfl⟩)
        rw [hs]
        rfl
      simp [strongMetricSource, htest]
    simp only [hz, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)

end QG.Scalar.Fields
