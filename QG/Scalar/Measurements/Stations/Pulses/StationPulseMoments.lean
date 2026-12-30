import QG.Scalar.Measurements.Stations.Pulses.StationPulseUnit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Endpoint phases and the first two weighted moments of the station pulse. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares
open private stationCis_add stationCis_conj from QG.Scalar.Measurements.Stations.Pulses.StationPulseRoot
open private stationCis_threePi from QG.Scalar.Measurements.Stations.Pulses.StationPulseUnit

set_option autoImplicit false

theorem stationPulseMoments {h : ℝ → ℝ} {σ : ℝ} (hp : pulse h σ) :
    let f := fun t => cis (2 * ∫ u in -σ..t, h u)
    (∀ t, HasDerivAt f (2*Complex.I*(h t:ℂ)*f t) t) ∧
    f (-σ) = 1 ∧ f σ = -1 ∧
    (∫ t in -σ..σ, (t:ℂ)*(h t:ℂ)*f t) = 0 ∧
    (∫ t in -σ..σ, (t:ℂ)^2*(h t:ℂ)*f t).re = 0 := by
  let f (t : ℝ) := cis (2 * ∫ u in -σ..t, h u)
  obtain ⟨hσ, hSmooth, hSupport, hEven, _, hMass, hMean, _⟩ := hp
  have hEvenAt (t : ℝ) : h (-t) = h t := hEven t
  change (∫ t in -σ..σ, f t) = 0 at hMean
  have hc : Continuous h := (hSmooth 0).continuous
  have hd (t : ℝ) : HasDerivAt f (2 * Complex.I * (h t : ℂ) * f t) t := by
    have hPrimitive := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-σ) t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hExp : HasDerivAt f (f t * (Complex.I * ((2 * h t : ℝ) : ℂ))) t :=
      ((hPrimitive.const_mul 2).ofReal_comp.const_mul Complex.I).cexp
    convert hExp using 1
    push_cast
    ring
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hIntervalMass : (∫ t in -σ..σ, h t) = 9 * Real.pi / 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -σ ≤ σ), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc,
      indicator_eq_self.2 (fun _ ht => hSupport (subset_closure ht))]
    exact hMass
  have hTurn : cis (9 * Real.pi) = -1 := by
    rw [show 9 * Real.pi = 3 * Real.pi + (3 * Real.pi + 3 * Real.pi) by ring,
      stationCis_add, stationCis_add, stationCis_threePi]
    norm_num
  have hLeft : f (-σ) = 1 := by simp [f, cis]
  have hRight : f σ = -1 := by
    dsimp only [f]
    rw [hIntervalMass, show 2 * (9 * Real.pi / 2) = 9 * Real.pi by ring]
    exact hTurn
  refine ⟨hd, hLeft, hRight, ?_, ?_⟩
  · have hContinuous : Continuous (fun t => 2 * Complex.I * (h t : ℂ) * f t) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hc)).mul hf
    have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t : ℝ => (t : ℂ)) (u' := fun _ => (1 : ℂ)) (v := f)
      Complex.continuous_ofReal.continuousOn hf.continuousOn
      (fun t _ => by simpa using (hasDerivAt_id t).ofReal_comp)
      (fun t _ => hd t) (continuous_const.intervalIntegrable (-σ) σ)
      (hContinuous.intervalIntegrable (-σ) σ)
    have hScalar (t : ℝ) : (t : ℂ) * (2 * Complex.I * (h t : ℂ) * f t) =
        (2 * Complex.I) * ((t : ℂ) * (h t : ℂ) * f t) := by ring
    simp_rw [hScalar, intervalIntegral.integral_const_mul] at hParts
    simp only [hLeft, hRight, mul_neg, mul_one, Complex.ofReal_neg, sub_self, one_mul, hMean]
      at hParts
    exact (mul_eq_zero.mp hParts).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  · have hReflect (t : ℝ) : f (-t) = -conj (f t) := by
      have hReflectIntegral : (∫ u in -σ..(-t), h u) = ∫ u in t..σ, h u := by
        simpa only [hEvenAt, neg_neg] using
          (intervalIntegral.integral_comp_neg (f := h) (a := -σ) (b := -t))
      have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable (-σ) t) (hc.intervalIntegrable t σ)
      have hPhase : 2 * (∫ u in -σ..(-t), h u) =
          9 * Real.pi + -(2 * ∫ u in -σ..t, h u) := by
        rw [hReflectIntegral]
        rw [hIntervalMass] at hAdd
        linarith only [hAdd]
      dsimp only [f]
      rw [hPhase, stationCis_add, hTurn, neg_one_mul, stationCis_conj]
    let q (t : ℝ) := (t : ℂ)^2 * (h t : ℂ) * f t
    have hOddConj (t : ℝ) : q (-t) = -conj (q t) := by
      simp only [q, hReflect, hEvenAt, Complex.ofReal_neg, neg_sq, mul_neg, map_mul, map_pow,
        Complex.conj_ofReal]
    have hIntegral := intervalIntegral.integral_comp_neg (f := q) (a := -σ) (b := σ)
    simp only [hOddConj, neg_neg, intervalIntegral.integral_neg, intervalIntegral.intervalIntegral_conj]
      at hIntegral
    have hRe := congrArg Complex.re hIntegral
    simp only [Complex.neg_re, Complex.conj_re] at hRe
    change (∫ t in -σ..σ, q t).re = 0
    linarith only [hRe]

end QG.Scalar.Measurements.Stations
