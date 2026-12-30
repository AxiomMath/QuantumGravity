import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierExtension

/-! The actual entrance first time derivative in the analytic Cauchy coefficients. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private timeCorrection timeRow cauchyHarmonicSource_add
  cauchyHarmonicSource_timeCorrection_zero cauchyHarmonicSource_timeCorrection_spatial from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialWaveGauge

open private shift_differentiableAt from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCauchy
open private partialD_slice_eq from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial
open private scalarTimeRateCoeff scalarTimeRateCoeff_sum from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialRates

private theorem harmonicCauchy_source_linear_unique {B : Tensor} {J K : Index → Tensor}
    (hB : B.IsSymm) (hB₀ : B 0 0 ≠ 0) (hJ : ∀ k, (J k).IsSymm)
    (hK : ∀ k, (K k).IsSymm) (hSpace : ∀ k : Axis, J k.succ = K k.succ)
    (hTime : ∀ i j : Axis, J 0 i.succ j.succ = K 0 i.succ j.succ)
    (hGaugeJ : ∀ i, cauchyHarmonicSource B J i = 0)
    (hGaugeK : ∀ i, cauchyHarmonicSource B K i = 0) : J = K := by
  let v : Index → ℝ := fun i => J 0 0 i - K 0 0 i
  have hDelta : J = K + timeCorrection v := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · ext i j
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [timeCorrection,timeRow,v]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Pi.add_apply, Matrix.add_apply, timeCorrection, Fin.cases_zero, timeRow,
            Matrix.of_apply, Fin.cases_succ, v]
          rw [(hJ 0).apply i.succ 0, (hK 0).apply i.succ 0]
          ring
        · simpa only [Pi.add_apply, Matrix.add_apply, timeCorrection, Fin.cases_zero, timeRow,
            Matrix.of_apply, Fin.cases_succ, add_zero] using hTime i j
    · simpa [timeCorrection] using hSpace i
  have hZero (i : Index) : cauchyHarmonicSource B (timeCorrection v) i = 0 := by
    have h := hGaugeJ i
    rw [hDelta,cauchyHarmonicSource_add,hGaugeK,zero_add] at h
    exact h
  have hV : v = 0 := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · have h := hZero 0
      rw [cauchyHarmonicSource_timeCorrection_zero B hB, div_eq_zero_iff, mul_eq_zero] at h
      simpa [hB₀] using h
    · have h := hZero k.succ
      rw [cauchyHarmonicSource_timeCorrection_spatial, mul_eq_zero] at h
      simpa [hB₀] using h
  rw [hDelta,hV]
  funext k
  ext i j
  refine Fin.cases ?_ (fun k => ?_) k
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [timeCorrection,timeRow]
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [timeCorrection,timeRow]
  · simp [timeCorrection]

private theorem cauchy_metric_source_zero {g : Metric4} {p : ScalarModel.Four}
    (hs : ∀ q, (g q).IsSymm) (hdet : (g p).det ≠ 0) (hg : waveGauge g p) (i : Index) :
    cauchyHarmonicSource (g p)⁻¹ (fun k => Gauge.matrixD g k p) i = 0 := by
  change Gauge.harmonicSource g i p = 0
  rw [Gauge.harmonicSource_eq_lowered (isUnit_iff_ne_zero.mpr hdet) (Eventually.of_forall hs)]
  exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hg k)

private theorem cauchy_matrixD_symm {g : Metric4} (hg : ∀ q, (g q).IsSymm)
    (k : Index) (p : ScalarModel.Four) : (Gauge.matrixD g k p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Gauge.matrixD_apply]
  rw [show (fun q => g q j i) = fun q => g q i j from funext fun q => (hg q).apply i j]

set_option maxHeartbeats 1400000 in
/-- Gauge and the prescribed ADM slice uniquely fix the physical first time
derivative, including the lapse and shift components. -/
theorem CylinderInitialSlice.timeRate_eq_coefficients
    {c : Constants} {a : Aux} {y : Amp} {Z : Development}
    (h : CylinderInitialSlice c a y Z) (x : Space3) :
    let H := baseDensityValues c y a x
    let D := baseDensityRates c y a x
    (∀ i j, d4 (carrierField Z (.inl (i,j))) 0 (-1,x) =
      ∑ l, metricCauchyCoefficient c (0,i,j) l (densityValueOffset H) * D.entry l) ∧
    d4 (carrierField Z (.inr ())) 0 (-1,x) =
      ∑ l, scalarTimeRateCoeff l (densityValueOffset H) * D.entry l := by
  obtain ⟨Y,hY,hYG,hYS,hYR,hYφ,_,_,hYJ,hYT⟩ :=
    exists_harmonicCauchyExtension_with_metricJet (n := 1) le_rfl c y a (-1) h.smooth
      (fun f hf => ((h.regular f hf).1).of_le (by decide)) (fun x => ⟨(h.margin x).2.1,(h.margin x).2.2.1⟩)
  have hg (x : Space3) : Z.1 (-1,x) = Y.1 (-1,x) := (h.develops x).1.trans (hY x).1.symm
  have hφ (x : Space3) : Z.2 (-1,x) = Y.2 (-1,x) := (h.develops x).2.1.trans (hY x).2.1.symm
  have hZD (x : Space3) (i j : Index) :=
    ((h.metricSmooth i j).of_le (by decide : (1 : ℕ∞ω) ≤ 44)).differentiable one_ne_zero (-1,x)
  have hYD (x : Space3) (i j : Index) := (hYR i j).differentiable one_ne_zero (-1,x)
  have hSp (i : Axis) : Gauge.matrixD Z.1 i.succ (-1,x) = Gauge.matrixD Y.1 i.succ (-1,x) := by
    ext j k
    rw [Gauge.matrixD_apply,Gauge.matrixD_apply, ← partialD_slice_eq (hZD x j k),
      ← partialD_slice_eq (hYD x j k)]
    exact congrArg (fun f => partialD f i x) (funext fun r => congrArg (fun M : Tensor => M j k) (hg r))
  have hφSp (i : Axis) : d4 Z.2 i.succ (-1,x) = d4 Y.2 i.succ (-1,x) := by
    rw [← partialD_slice_eq (((h.scalarSmooth).of_le (by decide : (1 : ℕ∞ω) ≤ 44)).differentiable one_ne_zero _),
      ← partialD_slice_eq (hYφ.differentiable one_ne_zero _),funext hφ]
  have hpZ : (spatialBlock (Z.1 (-1,x))).PosDef := by
    simpa only [(h.develops x).1, Pi.zero_apply, add_zero] using (h.margin x).2.2.2.1
  have hpY : (spatialBlock (Y.1 (-1,x))).PosDef := by rwa [← hg x]
  have hShift (i j : Axis) :
      d4 (fun q => shiftOf (Z.1 q) i) j.succ (-1,x) =
        d4 (fun q => shiftOf (Y.1 q) i) j.succ (-1,x) := by
    rw [← partialD_slice_eq (shift_differentiableAt (hZD x) hpZ i),
      ← partialD_slice_eq (shift_differentiableAt (hYD x) hpY i)]
    exact congrArg (fun f => partialD f j x)
      (funext fun r => congrArg (fun M : Tensor => shiftOf M i) (hg r))
  have hTime (i j : Axis) :
      Gauge.matrixD Z.1 0 (-1,x) i.succ j.succ = Gauge.matrixD Y.1 0 (-1,x) i.succ j.succ := by
    rw [Gauge.matrixD_apply,Gauge.matrixD_apply,(h.develops x).2.2.2 i j,(hY x).2.2.2 i j]
    simp only [hg x, hShift]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← Gauge.matrixD_apply, hSp k, Gauge.matrixD_apply]
  have hScalar : d4 Z.2 0 (-1,x) = d4 Y.2 0 (-1,x) := by
    rw [(h.develops x).2.2.1,(hY x).2.2.1]
    simp only [hg x,hφSp]
  have hdet : (Z.1 (-1,x)).det ≠ 0 := by
    have hneg := (h.margin x).2.2.2.2
    rw [(h.develops x).1]
    simpa only [Pi.zero_apply,add_zero] using hneg.ne
  have hB₀ : ((Z.1 (-1,x))⁻¹) 0 0 ≠ 0 := by
    rw [(h.develops x).1,liftMetric,inverse_assemble_time_time _ _ _ (h.margin x).2.1 (h.margin x).2.2.1]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ (h.margin x).2.2.1.ne')
  have hYdet : (Y.1 (-1,x)).det ≠ 0 := by rwa [← hg x]
  have hJet := harmonicCauchy_source_linear_unique ((h.symmetric (-1,x)).inv) hB₀
    (fun k => cauchy_matrixD_symm h.symmetric k _) (fun k => cauchy_matrixD_symm hYS k _)
    hSp hTime (cauchy_metric_source_zero h.symmetric hdet (h.gauge x))
    (by rw [hg x]; exact cauchy_metric_source_zero hYS hYdet (hYG x))
  dsimp only
  constructor
  · intro i j
    simp only [carrierField,Sum.elim_inl,d4,fderiv_sub_const]
    change d4 (fun q => Z.1 q i j) 0 (-1,x) = _
    rw [← Gauge.matrixD_apply,congrFun hJet 0,Gauge.matrixD_apply,hYJ,metricCauchyCoefficient_sum]
    simp only [liftMetric,baseDensityValues,densityValues, Energy.metric_data]
    rfl
  · rw [carrierField,Sum.elim_inr,hScalar,hYT,scalarTimeRateCoeff_sum]

end QG.Scalar.Geometry.AuxiliaryPrice
