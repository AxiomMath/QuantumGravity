import QG.Scalar.Fields.Reconstruction.SourcedInverseKernel
import QG.Scalar.Fields.Reconstruction.SourcedVariation

/-! First variation of the actual compact scalar source action. -/

noncomputable section
open Filter Set MeasureTheory Matrix
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical QG.Scalar.Geometry

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 950000

/-- On a compact smooth auxiliary test, the derivative of the integrated
scalar source equals the integral of the pointwise derivative. The initial
sourced margins are needed only on the spatial support of the source. -/
theorem energySource_integral_hasDerivAt {c : Constants} {y : Amp} {a v : Aux}
    {m : Space3 → Tensor} (hy : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    (hm : Continuous m) (hmK : HasCompactSupport m) (hv : QG.ScalarModel.variation v)
    (hmargins : ∀ x ∈ tsupport m, sourceMetricMargins (liftMetric c y a x + m x)) :
    HasDerivAt (fun τ : ℝ => ∫ x, Energy.source c y m (a + τ • v) x)
      (metricSourceVariation c y m a v) 0 := by
  let K := tsupport m
  let Z (x : Space3) : SourceCoordinates := (sourceFieldCoordinates c y a x, fun k l => m x k l)
  let U := auxiliaryJetAt v
  let P (q : ℝ × Space3) := sourceTestPoint (Z q.2) (U q.2) (U q.2) 0 q.1
  have hK : IsCompact K := hmK
  have hV : Continuous (fun x => (baseDensityValues c y a x).coords) :=
    (continuous_pi fun i => continuous_pi fun j => (hr.metric i j).continuous).prodMk
      (hr.n.continuous.prodMk (continuous_pi fun i => (hr.v i).continuous))
  have hZ : Continuous Z := (hV.prodMk ((Energy.velocity_smooth hy sc).continuous.prodMk
    (continuous_pi fun j => (partialD_smooth (m := 1) (Energy.position_smooth hy sc) j).continuous))).prodMk
    (continuous_pi fun k => continuous_pi fun l => (continuous_apply l).comp ((continuous_apply k).comp hm))
  have hU : Continuous U := by
    apply continuous_pi
    intro i
    rcases i with i | ⟨i,k⟩
    · exact ((hv _ (auxiliarySlot_mem v i)).2 1).continuous
    · exact (partialD_smooth (m := 1) ((hv _ (auxiliarySlot_mem v i)).2 2) k).continuous
  have hP : Continuous P := by
    have hsc : Continuous (fun q : ℝ × Space3 => q.1 • U q.2) :=
      continuous_fst.smul (hU.comp continuous_snd)
    simpa only [P, sourceTestPoint, zero_smul, zero_add, Function.comp_apply] using (hZ.comp continuous_snd).prodMk hsc
  have hg (x : Space3) : sourceBaseMetric (P (0,x)) = liftMetric c y a x := by
    simp only [P, Z, sourceTestPoint, sourceFieldCoordinates, sourceBaseMetric, zero_smul, add_zero,
      Pi.zero_apply, zero_mul, liftMetric, baseDensityValues, densityValues, DensityValues.coords,
      Energy.multipliers, Energy.metric_data]
    rfl
  have hg' (x : Space3) : sourcePerturbedMetric (P (0,x)) = liftMetric c y a x + m x := by
    rw [sourcePerturbedMetric, hg]
    rfl
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, P (t,x) ∈ sourceMarginDomain := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hp : P (0,x) ∈ sourceMarginDomain := by
      change sourceMetricMargins (sourceBaseMetric (P (0,x))) ∧
        sourceMetricMargins (sourcePerturbedMetric (P (0,x)))
      rw [hg,hg']
      have hb := zeroSource_margins (hr.positive x) (hr.lapse x)
      simp only [Pi.zero_apply, add_zero] at hb
      exact ⟨⟨hb.1.det_pos,hb.2⟩, hmargins x hx⟩
    exact (hP.continuousAt (x := (0,x))).eventually (sourceMarginDomain_open.eventually_mem hp)
  obtain ⟨r₀,hr₀,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := r₀ / 2
  let S := Icc (-r) r
  have hr' : 0 < r := half_pos hr₀
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr', hr'⟩
  have hrect {t : ℝ} (ht : t ∈ S) {x : Space3} (hx : x ∈ K) : P (t,x) ∈ sourceMarginDomain := by
    apply hball _ x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt (half_lt_self hr₀)
  let F (s : ℝ) (x : Space3) := sourceJetDensity (P (s,x))
  let D (s : ℝ) (x : Space3) := sourceTestD (Z x) (U x) (U x) 0 s
  have hF : ContinuousOn (fun q : ℝ × Space3 => F q.1 q.2) (S ×ˢ K) := by
    intro q hq
    have hgood := hrect hq.1 hq.2
    exact ((sourceJetDensity_smooth (P q) hgood.1 hgood.2 (n := 0)).continuousAt.comp
      (hP.continuousAt (x := q))).continuousWithinAt
  have hD : ContinuousOn (fun q : ℝ × Space3 => D q.1 q.2) (S ×ˢ K) := by
    intro q hq
    have hgood := hrect hq.1 hq.2
    have hD' := (sourceJetDensity_smooth (P q) hgood.1 hgood.2 (n := 2)).fderiv_right (m := 1) (by norm_num)
    have hv' : Continuous (fun p : ℝ × Space3 => ((0,U p.2) : SourceJetCoordinates)) :=
      continuous_const.prodMk (hU.comp continuous_snd)
    exact ((hD'.continuousAt.comp (hP.continuousAt (x := q))).clm_apply hv'.continuousAt).continuousWithinAt
  have hder (x : Space3) (hx : x ∈ K) (s : ℝ) (hs : s ∈ S) :
      HasDerivAt (fun t => F t x) (D s x) s :=
    sourceTestD_hasDerivAt (Z x) (U x) (U x) 0 s (hrect hs hx)
  have he (s : ℝ) (x : Space3) : F s x = Energy.source c y m (a + s • v) x := by
    simpa only [F, P, U, Z, sourceTestPoint, zero_smul, add_zero] using
      sourceJetDensity_eq_source c y a v v m x 0 s
  have hEqFun : (fun s => ∫ x in K, F s x) = (fun s : ℝ => ∫ x, Energy.source c y m (a + s • v) x) := by
    funext s
    simp only [he]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Energy.source_off c y m _ x (image_eq_zero_of_notMem_tsupport hx)
  have hEqDer : (∫ x in K, D 0 x) = metricSourceVariation c y m a v := by
    unfold metricSourceVariation
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x =>
      deriv (fun t : ℝ => Energy.source c y m (a + t • v) x) 0) (by
        intro x hx
        have hzero (t : ℝ) : Energy.source c y m (a + t • v) x = 0 :=
          Energy.source_off c y m _ x (image_eq_zero_of_notMem_tsupport hx)
        simp only [hzero, deriv_const])]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hd := hder x hx 0 (Ioo_subset_Icc_self h0)
    simp only [he] at hd
    exact hd.deriv.symm
  have hi := compact_integral_hasDerivAt hK h0 hF hD hder
  rwa [hEqFun,hEqDer] at hi

end QG.Scalar.Fields
