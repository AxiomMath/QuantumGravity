import QG.Scalar.Measurements.Area.Traces.RadialEnergy

/-! Integration by parts with the terminal radial moment. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open Area.Cone

open private moment terminalMoment scaledMoment scaledMoment_hasDerivAt RadialEnergyData.momentInt
  from QG.Scalar.Measurements.Area.Traces.RadialEnergy

set_option autoImplicit false

theorem stationRayParts {d : ℝ} (hd : 0 < d) (n : ℕ) {f W : ℝ → ℝ}
    (hf : RadialEnergyData n f) (hOff : ∀ r > d, f r = 0)
    (hW : ContDiff ℝ ∞ W) (h₀ : ∃ δ > (0:ℝ), ∀ r < δ, W r = 0) :
    (∫ r in (0:ℝ)..d, f r * deriv W r) =
      ∫ r in (0:ℝ)..d, (f r - (n:ℝ)*scaledMoment n f r) *
        (deriv W r + (n:ℝ)*(W r/r)) := by
  obtain ⟨δ, hδ, hZero⟩ := h₀
  let P := scaledMoment n f
  let A (r : ℝ) := f r * deriv W r
  let B (r : ℝ) := (f r - (n:ℝ)*P r) * (deriv W r + (n:ℝ)*(W r/r))
  let boundary (r : ℝ) := (n:ℝ) * (W r * P r)
  change (∫ r in (0:ℝ)..d, A r) = ∫ r in (0:ℝ)..d, B r
  have hP (r : ℝ) (hr : 0 < r) : HasDerivAt P (((n:ℝ)*P r-f r)/r) r :=
    scaledMoment_hasDerivAt hf.smooth.continuousOn (RadialEnergyData.momentInt hf) hr
  have hPc : ContinuousOn P (Ioi 0) :=
    fun r hr => (hP r hr).continuousAt.continuousWithinAt
  have hWZeroDeriv {r : ℝ} (hr : r < δ) : deriv W r = 0 := by
    apply HasDerivAt.deriv
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with x hx using hZero x hx
  have hZeroTerms (r : ℝ) (hr : r < δ) : A r = 0 ∧ B r = 0 := by
    simp [A, B, hWZeroDeriv hr, hZero r hr]
  have hContinuous {g : ℝ → ℝ} (hPositive : ContinuousOn g (Ioi 0))
      (hVanish : ∀ r < δ, g r = 0) : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : 0 < r
    · exact hPositive.continuousAt (Ioi_mem_nhds hr)
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ((le_of_not_gt hr).trans_lt hδ)] with x hx using hVanish x hx
  have hWc : Continuous (deriv W) := hW.continuous_deriv (by simp)
  have hA : Continuous A := hContinuous (hf.smooth.continuousOn.mul hWc.continuousOn)
    (fun r hr => (hZeroTerms r hr).1)
  have hB : Continuous B := hContinuous
    ((hf.smooth.continuousOn.sub (continuousOn_const.mul hPc)).mul
      (hWc.continuousOn.add (continuousOn_const.mul
        (hW.continuous.continuousOn.div continuous_id.continuousOn
          (fun r hr => (mem_Ioi.mp hr).ne')))))
    (fun r hr => (hZeroTerms r hr).2)
  have hDeriv (r : ℝ) : HasDerivAt boundary (A r - B r) r := by
    by_cases hr : 0 < r
    · have hWd := (hW.differentiable (by simp) r).hasDerivAt
      refine ((hWd.mul (hP r hr)).const_mul (n:ℝ)).congr_deriv ?_
      dsimp only [A, B]
      field_simp [hr.ne']
      ring
    · obtain ⟨hA₀, hB₀⟩ := hZeroTerms r ((le_of_not_gt hr).trans_lt hδ)
      rw [hA₀, hB₀, sub_zero]
      apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ((le_of_not_gt hr).trans_lt hδ)] with x hx
      simp [boundary, hZero x hx]
  have hPd : P d = 0 := by
    have hMoment : (∫ r in Ioi d, moment n f r) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      simp [moment, hOff r hr]
    simp [P, scaledMoment, terminalMoment, hMoment]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le
    (fun r _ => (hDeriv r).continuousAt.continuousWithinAt) (fun r _ => hDeriv r)
    ((hA.sub hB).intervalIntegrable 0 d)
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable 0 d) (hB.intervalIntegrable 0 d),
    show boundary d = 0 by simp [boundary, hPd],
    show boundary 0 = 0 by simp [boundary, hZero 0 hδ], sub_zero] at hFTC
  exact sub_eq_zero.mp hFTC

end QG.Scalar.Measurements.Stations
