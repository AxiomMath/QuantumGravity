import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import QG.Scalar.Measurements.Stations.Cells.StationRadialPair

/-! The boundary term and the mixed derivative of the radial null propagator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationRadialNull (P : ℝ → ℝ) (h : ℝ × ℝ → ℝ) :=
  stationRadialPair (stationRadialGate (stationRadialKernel P)) h

def stationRadialNullU (P : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  stationRadialPair (stationRadialGate (stationRadialKernelU P)) h u v -
    ∫ V in Ici v, h (u,V)

private theorem stationRadialNull_slice_continuous {h : ℝ × ℝ → ℝ} (hh : Continuous h) (u : ℝ) :
    Continuous (fun V : ℝ => h (u,V)) :=
  hh.comp (continuous_const.prodMk continuous_id)

private theorem stationRadialNull_outside {h : ℝ × ℝ → ℝ} (u : ℝ) {V : ℝ}
    (hV : V ∉ Prod.snd '' tsupport h) : h (u,V) = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hp => hV ⟨(u,V), hp, rfl⟩)

private theorem stationRadialNull_tail_continuous {h : ℝ × ℝ → ℝ}
    (hh : Continuous h) (hc : HasCompactSupport h) (v : ℝ) :
    Continuous (fun u : ℝ => ∫ V in Ici v, h (u,V)) := by
  let S := Prod.snd '' tsupport h
  have hS : IsCompact S := hc.image continuous_snd
  obtain ⟨C, hC⟩ := hh.bounded_above_of_compact_support hc
  have hBound : Integrable (S.indicator (fun _ => C)) (volume.restrict (Ici v)) :=
    ((integrableOn_const (μ := (volume : Measure ℝ)) hS.measure_lt_top.ne).integrable_indicator
      hS.measurableSet).integrableOn
  apply continuous_of_dominated (μ := volume.restrict (Ici v)) (bound := S.indicator (fun _ => C))
  · exact fun u => (stationRadialNull_slice_continuous hh u).aestronglyMeasurable
  · intro u
    refine Eventually.of_forall fun V => ?_
    by_cases hV : V ∈ S
    · rw [indicator_of_mem hV]
      exact hC (u,V)
    · rw [indicator_of_notMem hV, stationRadialNull_outside u hV, norm_zero]
  · exact hBound
  · exact Eventually.of_forall fun _ => hh.comp (continuous_id.prodMk continuous_const)

private theorem stationRadialNull_tail_deriv {h : ℝ × ℝ → ℝ}
    (hh : Continuous h) (hc : HasCompactSupport h) (u v : ℝ) :
    HasDerivAt (fun w => ∫ V in Ici w, h (u,V)) (-h (u,v)) v := by
  let f (V : ℝ) := h (u,V)
  have hCont : Continuous f := stationRadialNull_slice_continuous hh u
  have hSupp : HasCompactSupport f := by
    refine HasCompactSupport.intro (hc.image continuous_snd) fun V hV => ?_
    exact stationRadialNull_outside u hV
  have hInt : Integrable f := hCont.integrable_of_hasCompactSupport hSupp
  have hFTC := intervalIntegral.integral_hasDerivAt_left (hCont.intervalIntegrable v v)
    hCont.aestronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt
  apply (hFTC.add_const (∫ V in Ici v, f V)).congr_of_eventuallyEq
  refine Eventually.of_forall fun w => ?_
  change (∫ V in Ici w, f V) = (∫ V in w..v, f V) + ∫ V in Ici v, f V
  rw [← intervalIntegral.integral_Ici_sub_Ici' hInt.integrableOn hInt.integrableOn,
    sub_add_cancel]

private theorem stationRadialNull_rectangle {h : ℝ × ℝ → ℝ}
    (hh : Integrable h) {u v : ℝ} (hu : u ≤ v) :
    (∫ p in Icc u v ×ˢ Ici v, h p) = ∫ U in u..v, ∫ V in Ici v, h (U,V) := by
  rw [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc]
  change (∫ p, h p ∂(((volume : Measure ℝ).prod volume).restrict (Icc u v ×ˢ Ici v))) = _
  rw [← Measure.prod_restrict]
  exact integral_prod h (by rw [Measure.prod_restrict]; exact hh.integrableOn)

private theorem stationRadialNull_split {P : ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (h0 : P 0 = 1) (hh : Integrable h) {u v : ℝ} (hu : u ≤ v)
    (hGate : Integrable (fun p : ℝ × ℝ => stationRadialGate (stationRadialKernel P) u v p.1 p.2 * h p)) :
    stationRadialNull P h u v =
      stationRadialPair (stationRadialDelta P) h u v + ∫ U in u..v, ∫ V in Ici v, h (U,V) := by
  let S := Icc u v ×ˢ Ici v
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ici
  have hIndicator : Integrable (S.indicator h) := hh.indicator hS
  have hSplit : (fun p : ℝ × ℝ => stationRadialDelta P u v p.1 p.2 * h p) =
      fun p => stationRadialGate (stationRadialKernel P) u v p.1 p.2 * h p - S.indicator h p := by
    funext p
    by_cases hp : u ≤ p.1 ∧ p.1 ≤ v ∧ v ≤ p.2
    · have hMem : p ∈ S := ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
      simp only [stationRadialDelta, stationRadialGate, ite_eq_left hp, indicator_of_mem hMem,
        h0, sub_mul, one_mul]
    · have hMem : p ∉ S := fun h => hp ⟨h.1.1, h.1.2, h.2⟩
      simp only [stationRadialDelta, stationRadialGate, ite_eq_right hp, indicator_of_notMem hMem,
        sub_zero]
  unfold stationRadialNull stationRadialPair
  rw [hSplit, integral_sub hGate hIndicator, integral_indicator hS, stationRadialNull_rectangle hh hu]
  ring

/-- The constant kernel contributes the boundary source to the mixed derivative. -/
theorem stationRadialNull_deriv {P : ℝ → ℝ} {a : ℝ}
    (hP : ContDiff ℝ ∞ P) (h0 : P 0 = 1)
    (hODE : ∀ t : ℝ, t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t + a*P t = 0)
    {h : ℝ × ℝ → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) {u v : ℝ} (hu : u < v) :
    HasDerivAt (fun w => stationRadialNull P h w v) (stationRadialNullU P h u v) u ∧
    HasDerivAt (fun w => stationRadialNullU P h u w)
      (h (u,v) - a/(v-u)^2 * stationRadialNull P h u v) v := by
  have hInt : Integrable h := hh.integrable_of_hasCompactSupport hc
  obtain ⟨_, _, hDelta, hMixed⟩ := stationRadialPair_deriv hP hODE hInt hu
  have hTailCont := stationRadialNull_tail_continuous hh hc v
  have hBound := intervalIntegral.integral_hasDerivAt_left (hTailCont.intervalIntegrable u v)
    hTailCont.aestronglyMeasurable.stronglyMeasurableAtFilter hTailCont.continuousAt
  constructor
  · have hSum := hDelta.add hBound
    rw [← sub_eq_add_neg, ← stationRadialNullU] at hSum
    apply hSum.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hu] with w hw
    exact stationRadialNull_split h0 hInt hw.le (stationRadialPair_deriv hP hODE hInt hw).1
  · have hSub := hMixed.sub (stationRadialNull_tail_deriv hh hc u v)
    change HasDerivAt (fun w => stationRadialNullU P h u w)
      (-(a/(v-u)^2) * stationRadialNull P h u v - -h (u,v)) v at hSub
    convert hSub using 1
    ring

end QG.Scalar.Measurements.Stations
