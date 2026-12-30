import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredAverageContinuity
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredDeflection
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds

/-! The normalized rest average and the ordered-time integral commute. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private mixedMeasuredEndpoint continuous_mixedMeasuredEndpoint measurable_fixedTotalMeasuredCrossing
  from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredAverageContinuity
open private narrowBand narrowBand_bounds from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredDeflection
open private mixedDuhamelTimes_compact from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds

private theorem mixedMeasured_weight_to_ball {m δ : ℝ} (hδ : 0 < δ)
    (hB : Metric.ball (m, (0 : Space3)) δ ⊆ futureCone) (f : Four → ℂ) :
    (∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • f P) =
      ∫ P in Metric.ball (m, (0 : Space3)) δ,
        ((volume : Measure Four).real (Metric.ball 0 δ))⁻¹ • f P := by
  let B := Metric.ball (m, (0 : Space3)) δ
  let κ := ((volume : Measure Four).real (Metric.ball 0 δ))⁻¹
  have he (P : Four) : ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • f P =
      B.indicator (fun Q => κ • f Q) P := by
    rw [restWeight_sq hδ]
    change B.indicator (fun _ => κ) P • f P = _
    by_cases hP : P ∈ B
    · rw [indicator_of_mem hP, indicator_of_mem hP]
    · rw [indicator_of_notMem hP, indicator_of_notMem hP, zero_smul]
  simp_rw [he]
  rw [integral_indicator Metric.isOpen_ball.measurableSet, Measure.restrict_restrict
    Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hB]

set_option maxHeartbeats 1800000 in
/-- Averaging the measured mixed kernel preserves its diagonal term and
integrates the two-crossing correction in either order. -/
theorem fixedTotalMeasured_average (A : CollisionData) (c : Constants) (α : Adjustment)
    (G : ∀ P : futureCone, BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    (hG : ∀ (s : ℝ) (w : (fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future).E),
      Continuous (fun P : futureCone => (fixedTotalRestGroup P P.property (G P)).U s w))
    (hColumn : Continuous (fixedTotalPhysicalMixedColumnLp A c))
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4) {u v : Angular}
    (hu : AngularTest u) (hv : AngularTest v) :
    let w (P : Four) := ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2)
    (∫ P in futureCone, w P • fixedTotalMeasuredAngularPair A c α G u v P) =
      (∫ P in futureCone, w P •
        angularPair (angularSeries (boostedOrderedSG c (adjusted A α) true P))
          (mixedChartSpin u P) (mixedChartSpin v P)) -
      ∫ s, (∫ P in futureCone, w P • fixedTotalMeasuredCrossing A c α G hu.1 hv.1 s P)
        ∂mixedDuhamelMeasure := by
  dsimp only
  let B := Metric.ball (m, (0 : Space3)) δ
  let K := narrowBand m δ
  let κ := ((volume : Measure Four).real (Metric.ball 0 δ))⁻¹
  let μ := (volume : Measure Four).restrict B
  let diag (P : Four) := angularPair (angularSeries (boostedOrderedSG c (adjusted A α) true P))
    (mixedChartSpin u P) (mixedChartSpin v P)
  let F (z : Four × (ℝ × ℝ)) := κ • fixedTotalMeasuredCrossing A c α G hu.1 hv.1 z.2 z.1
  have hKsub : K ⊆ futureCone := fun _ hP => (narrowBand_bounds hm hδm hP).1
  have hBsub : B ⊆ futureCone := Metric.ball_subset_closedBall.trans hKsub
  have hK : IsCompact K := isCompact_closedBall _ _
  have hBμ : ∀ᵐ P ∂μ, P ∈ B := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hDiag : Integrable (fun P => κ • diag P) μ := by
    have hd : ContinuousOn diag K := fun P hP =>
      (continuousAt_adjustedMixedAngularPair c (adjusted A α) (hKsub hP) hu hv).continuousWithinAt
    have hκ : ContinuousOn (fun _ : Four => κ) K := continuousOn_const
    exact ((hκ.smul hd).integrableOn_compact hK).mono_set Metric.ball_subset_closedBall
  have hCompact : IsCompact (Subtype.val ⁻¹' K : Set futureCone) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hK
    · simpa only [Subtype.range_coe] using hKsub
  let E (z : futureCone × (ℝ × ℝ)) :=
    ‖mixedMeasuredEndpoint A c α v hv.1 z.1 (z.2.2-1)‖ *
      ‖mixedMeasuredEndpoint A c α u hu.1 z.1 z.2.1‖
  have hE : Continuous E :=
    (((continuous_mixedMeasuredEndpoint A c α hColumn v hv.1).comp
      (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).sub continuous_const))).norm).mul
    (((continuous_mixedMeasuredEndpoint A c α hColumn u hu.1).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).norm)
  obtain ⟨C,hC⟩ := ((hCompact.prod mixedDuhamelTimes_compact).image hE).bddAbove
  let : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ] using
    (measure_ball_lt_top : (volume : Measure Four) B < ⊤)⟩
  have hF : Integrable F (μ.prod mixedDuhamelMeasure) := by
    have hκ : Measurable (fun _ : Four × (ℝ × ℝ) => κ) := measurable_const
    have hMeas : Measurable F :=
      hκ.smul (measurable_fixedTotalMeasuredCrossing A c α G hG hColumn hu.1 hv.1)
    refine Integrable.of_bound hMeas.aestronglyMeasurable (‖κ‖ * C) ?_
    have ht : ∀ᵐ s ∂mixedDuhamelMeasure, s ∈ mixedDuhamelTimes :=
      ae_restrict_mem measurableSet_mixedDuhamelTimes
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBμ,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz hs
    let P : futureCone := ⟨z.1, hBsub hz⟩
    have hc : E (P,z.2) ≤ C := hC ⟨(P,z.2), ⟨Metric.ball_subset_closedBall hz, hs⟩, rfl⟩
    change ‖κ • fixedTotalMeasuredCrossing A c α G hu.1 hv.1 z.2 P‖ ≤ _
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine le_trans ?_ hc
    rw [fixedTotalMeasuredCrossing_of_mem]
    change ‖⟪mixedMeasuredEndpoint A c α v hv.1 P (z.2.2-1),
      (fixedTotalRestGroup P P.property (G P)).U (z.2.2-z.2.1)
        (mixedMeasuredEndpoint A c α u hu.1 P z.2.1)⟫_ℂ‖ ≤ E (P,z.2)
    simpa only [E, LinearIsometryEquiv.norm_map] using
      norm_inner_le_norm (𝕜 := ℂ) (mixedMeasuredEndpoint A c α v hv.1 P (z.2.2-1))
        ((fixedTotalRestGroup P P.property (G P)).U (z.2.2-z.2.1)
          (mixedMeasuredEndpoint A c α u hu.1 P z.2.1))
  simp_rw [mixedMeasured_weight_to_ball hδ hBsub]
  change (∫ P, κ • fixedTotalMeasuredAngularPair A c α G u v P ∂μ) =
    (∫ P, κ • diag P ∂μ) - ∫ s, (∫ P, F (P,s) ∂μ) ∂mixedDuhamelMeasure
  calc
    _ = ∫ P, (κ • diag P) - ∫ s, F (P,s) ∂mixedDuhamelMeasure ∂μ := by
      apply integral_congr_ae
      filter_upwards [hBμ] with P hP
      let Q : futureCone := ⟨P, hBsub hP⟩
      change κ • fixedTotalMeasuredAngularPair A c α G u v Q =
        (κ • diag Q) - ∫ s, F (Q,s) ∂mixedDuhamelMeasure
      rw [fixedTotalMeasuredAngularPair_of_mem,
        angularPair_fixedTotalMeasuredKernel_mixedChartSpin A c α G hu.1 hv.1, smul_sub]
      congr 1
      rw [← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun s =>
        congrArg (fun z : ℂ => κ • z) (fixedTotalMeasuredCrossing_of_mem A c α G hu.1 hv.1 s Q).symm)
    _ = _ := by
      rw [integral_sub hDiag hF.integral_prod_left]
      rw [integral_integral_swap (f := fun P s => F (P,s)) hF]

end QG.Scalar.Scattering
