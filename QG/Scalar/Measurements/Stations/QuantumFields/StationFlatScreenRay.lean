import QG.Scalar.Measurements.Area.Traces.TensorTrace

/-! Radial nullity for the signed matched rays and its first variation. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Fields QG.Scalar.Geometry
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private geodesic_hasDerivAt_spray value_eq_of_continuousOn_deriv_zero
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedSky
open private freeVariationTensor matchedMetric_firstVariation hasDerivAt_metricPair
  flatDirection_affine zeroAmplitude_metric flatBlock_pair
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stationFlatScreen_ray_null {g : Metric4} {u : ℝ → Four} {R : ℝ}
    (hR : 0 < R) (hg : ∀ p, (g p)ᵀ = g p ∧ IsUnit (g p).det ∧
      ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hu : geodesic g u (Icc 0 R)) {V : Four}
    (hV : HasDerivWithinAt u V (Icc 0 R) 0) (h0 : metricPair (g (u 0)) V V = 0)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    metricPair (g (u r)) (deriv u r) (deriv u r) = 0 := by
  let d := derivWithin u (Icc 0 R)
  let f (t : ℝ) := metricPair (g (u t)) (d t) (d t)
  have hd : ContinuousOn d (Icc 0 R) :=
    (hu.1 1).continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  have hdu (t : ℝ) (ht : t ∈ Ioo 0 R) : d t = deriv u t :=
    derivWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  have hf : ContinuousOn f (Icc 0 R) := by
    unfold f metricPair
    apply continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    have h (k : Index) : ContinuousOn (fun t => at4 (d t) k) (Icc 0 R) := by
      simpa only [Function.comp_def, Gauge.coordinate_apply] using
        (Gauge.coordinate k).continuous.comp_continuousOn hd
    have hC : Continuous (fun p => g p i j) := continuous_iff_continuousAt.mpr
      fun p => ((hg p).2.2 i j).continuousAt
    exact ((hC.comp_continuousOn (hu.1 0).continuousOn).mul (h i)).mul (h j)
  have hD (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt f 0 t := by
    have h := geodesicSpray_metric_derivative_zero isOpen_univ
      (fun p _ => (hg p).1) (mem_univ _) (hg (u t)).2.1 (hg (u t)).2.2
      (geodesic_hasDerivAt_spray hu ht)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha
    simp only [f, hdu a ha]
  have hVal := value_eq_of_continuousOn_deriv_zero hR hr hf hD
  have he : d 0 = V := hV.derivWithin (uniqueDiffOn_Icc hR 0 ⟨le_rfl,hR.le⟩)
  simpa only [f, hdu r hr, he, h0] using hVal

private theorem stationFlatScreen_matched_null {c : Constants} {I : Band} {z : Amp}
    (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (n : Angle) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝 (0 : ℝ), metricPair (Canonical.FlatCone.metric c z a (U a n.val r))
      (deriv (U a n.val) r) (deriv (U a n.val) r) = 0 := by
  let R := r + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hn := mem_sphere_zero_iff_norm.mp n.property
  obtain ⟨E,_,screen,hSky⟩ := hU.2.1
  obtain ⟨ε,hε,_,hMatch⟩ := hSky R hR
  filter_upwards [flatCone_metric_regular c hz, hU.2.2 R hR,
    Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with a ha hGeo hεa
  obtain ⟨hp,hv,_,_⟩ := (hMatch a hεa).2.2 n.val hn
  refine stationFlatScreen_ray_null hR ha (hGeo _ hn) hv ?_ ⟨hr, by dsimp [R]; linarith⟩
  rw [hp, (hMatch a hεa).2.1, minkowski, real_inner_self_eq_norm_sq, hn]
  norm_num

private theorem stationFlatScreen_matched_rr {c : Constants} {I : Band} {z : Amp}
    (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (n : Angle) {r : ℝ} (hr : 0 < r) :
    let L : Four := (-1,n.val)
    let d := deriv (fun t => deriv (fun a => U a n.val t) 0) r
    metricPair (freeVariationTensor c z (2 * I.center-r,r • n.val)) L L +
      minkowski d L + minkowski L d = 0 := by
  have hn : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; exact zero_lt_one
  have hd := matchedSky_affineDisplacement_hasDerivAt hU hn hr
  have h := hasDerivAt_metricPair (matchedMetric_firstVariation hz hU n hr) hd hd
  have h₀ := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (stationFlatScreen_matched_null hz hU n hr)
  simpa only [flatDirection_affine hU,zeroAmplitude_metric,flatBlock_pair] using h.unique h₀

end QG.Scalar.Laboratory
