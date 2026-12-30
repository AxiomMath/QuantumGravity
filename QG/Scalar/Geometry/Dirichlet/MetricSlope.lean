import QG.Scalar.Geometry.Dirichlet.FieldResidual

/-! Analytic coefficient derivatives in the free metric directions. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- The metric input at zero auxiliary direction, one matrix entry at a time. -/
def freeMetric (c : Constants) (l : Axis × Axis) : Phase →L[ℝ] ScalarCompletion 2 :=
  metricInput c l.1 l.2 ∘L ContinuousLinearMap.inl ℝ Phase (Auxiliary 2)

private abbrev MetricEntries := Axis × Axis → ℝ

private def metricDirection (m : MetricEntries) : DensityValues :=
  ⟨Matrix.of fun a b => m (a, b), 0, 0⟩

private def variedMetric (H : DensityValues) (m : MetricEntries) : DensityValues :=
  ⟨H.metric + (metricDirection m).metric, H.lapseCorrection, H.shift⟩

private theorem variedMetric_smul (H : DensityValues) (m : MetricEntries) (t : ℝ) :
    variedMetric H (t • m) = H.shiftBy (metricDirection m) t := by
  have hm : (metricDirection (t • m)).metric = t • (metricDirection m).metric := by
    ext a b
    rfl
  change DensityValues.mk (H.metric + (metricDirection (t • m)).metric) H.lapseCorrection H.shift =
    DensityValues.mk (H.metric + t • (metricDirection m).metric)
      (H.lapseCorrection + t * 0) (fun a => H.shift a + t * 0)
  simp only [hm, mul_zero, add_zero]

private theorem variedMetric_zero (H : DensityValues) :
    variedMetric H 0 = H := by
  have hm : (metricDirection 0).metric = 0 := by
    ext a b
    rfl
  rw [variedMetric, hm, add_zero]

private theorem metric_deriv (c : Constants) (H : DensityValues) (hp : 0 < H.metric.det)
    (i j : RateIndex) (m : MetricEntries) :
    HasDerivAt (fun t : ℝ => rateEntry c (H.shiftBy (metricDirection m) t) i j)
      (fderiv ℝ (fun v : MetricEntries => rateEntry c (variedMetric H v) i j) 0 m) 0 := by
  have hH : DensityValuesSmoothAt (variedMetric H) 1 (0 : MetricEntries) := by
    constructor
    · intro a b
      change ContDiffAt ℝ 1 (fun v : MetricEntries => H.metric a b + v (a, b)) 0
      fun_prop
    · exact contDiffAt_const
    · intro a
      exact contDiffAt_const
  have hD (k : RateIndex) : DensityRatesSmoothAt (fun _ : MetricEntries => rateBasis k) 1 0 := by
    constructor <;> intros <;> exact contDiffAt_const
  have hs := densityRatePair_smooth c hH (hD i) (hD j) (by simpa only [variedMetric_zero] using hp)
  have hl : HasDerivAt (fun t : ℝ => t • m) m 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const m
  have hd := hs.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (zero_smul ℝ m).symm
  have he : (fun t : ℝ => rateEntry c (H.shiftBy (metricDirection m) t) i j) =
      (fun v : MetricEntries => rateEntry c (variedMetric H v) i j) ∘ (fun t : ℝ => t • m) := by
    funext t
    exact congrArg (fun J => rateEntry c J i j) (variedMetric_smul H m t).symm
  rw [he]
  exact hd

private def metricSlope (c : Constants) (i j : RateIndex) (l : Axis × Axis) (z : FieldInput)
    (x : Space3) : ℝ :=
  deriv (fun t : ℝ => rateEntry c ((fieldValues c z x).shiftBy (metricDirection (Pi.single l 1)) t)
    i j) 0

private theorem metricSlope_coefficient (c : Constants) (i j : RateIndex) (l : Axis × Axis) :
    Coefficient (metricSlope c i j l) := by
  let V := metricDirection (Pi.single l 1)
  have h0 : 0 < ((fieldValues c 0 0).shiftBy V 0).metric.det := by
    simpa [DensityValues.shiftBy] using fieldValues_origin_det c
  refine (((fieldValueFamily c).shiftBy V).pair h0 c (rateBasis i) (rateBasis j)).derivative ?_
  intro t x
  dsimp only
  rw [fieldValues_zero, fieldValues_zero]

private theorem fieldValues_shift_free (c : Constants) (z : FieldInput) (q : Phase) (x : Space3)
    (t : ℝ) : fieldValues c (z + t • (q, 0)) x =
      (fieldValues c z x).shiftBy (metricDirection fun l => scalarValue x (freeMetric c l q)) t := by
  let H := fieldValues c (z + t • (q, 0)) x
  let J := (fieldValues c z x).shiftBy (metricDirection fun l => scalarValue x (freeMetric c l q)) t
  have hm : H.metric = J.metric := by
    ext a b
    change kr a b + scalarValue x (metricInput c a b (z + t • (q, 0))) =
      (kr a b + scalarValue x (metricInput c a b z)) + t * scalarValue x (metricInput c a b (q, 0))
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hn : H.lapseCorrection = J.lapseCorrection := by
    change scalarValue x (lapseInput (z + t • (q, 0))) = scalarValue x (lapseInput z) + t * 0
    have h : lapseInput (q, 0) = 0 := (slot (true, none)).map_zero
    simp only [map_add, map_smul, h, smul_zero, mul_zero, add_zero]
  have hs : H.shift = J.shift := by
    funext a
    change scalarValue x (shiftInput a (z + t • (q, 0))) =
      scalarValue x (shiftInput a z) + t * 0
    have h : shiftInput a (q, 0) = 0 := (slot (true, some a)).map_zero
    simp only [map_add, map_smul, h, smul_zero, mul_zero, add_zero]
  change DensityValues.mk H.metric H.lapseCorrection H.shift =
    DensityValues.mk J.metric J.lapseCorrection J.shift
  rw [hm, hn, hs]

/-- On one strong neighborhood, the derivative in any free direction is
the contraction of the metric-entry derivatives with that direction. -/
theorem fieldRateCoefficient_metric_deriv (c : Constants) (i j : RateIndex) :
    ∃ d : Axis × Axis → FieldInput → Function3, (∀ l, Coefficient (d l)) ∧
      ∀ᶠ z in 𝓝 (0 : FieldInput), ∀ (q : Phase) (x : Space3),
        HasDerivAt (fun t : ℝ => rateEntry c (fieldValues c (z + t • (q, 0)) x) i j)
          (∑ l, d l z x * scalarValue x (freeMetric c l q)) 0 := by
  refine ⟨metricSlope c i j, metricSlope_coefficient c i j, ?_⟩
  obtain ⟨r, hr, hdet⟩ := fieldValues_det_pos_small c
  have hpos : ∀ᶠ z in 𝓝 (0 : FieldInput), ∀ x, 0 < (fieldValues c z x).metric.det :=
    Metric.eventually_nhds_iff.mpr ⟨r, hr, fun z hz =>
      hdet z (by simpa only [dist_zero_right] using hz)⟩
  filter_upwards [hpos] with z hz q x
  let m : MetricEntries := fun l => scalarValue x (freeMetric c l q)
  let L := fderiv ℝ (fun v : MetricEntries => rateEntry c (variedMetric (fieldValues c z x) v) i j) 0
  have hentry (l : Axis × Axis) : L (Pi.single l 1) = metricSlope c i j l z x :=
    (metric_deriv c (fieldValues c z x) (hz x) i j (Pi.single l 1)).deriv.symm
  have hsum : L m = ∑ l, metricSlope c i j l z x * m l := calc
    L m = L (∑ l, m l • Pi.single l 1) := congrArg L (pi_single_expand m)
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, hentry, mul_comm]
  simp_rw [fieldValues_shift_free]
  rw [← hsum]
  exact metric_deriv c (fieldValues c z x) (hz x) i j m

end QG.Scalar.Geometry.Dirichlet
