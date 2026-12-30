import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The signed pointer score for an unloaded survey copy. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Give the two pointer signs weights whose signed mean is `x`. -/
def stationSurveyScore (x : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1+x)/2) • Measure.dirac 1 +
    ENNReal.ofReal ((1-x)/2) • Measure.dirac (-1)

/-- A score in `[-1,1]` gives a probability law with first moment `x`. -/
theorem stationSurveyScore_law {x : ℝ} (hx : |x| ≤ 1) :
    IsProbabilityMeasure (stationSurveyScore x) ∧
    Integrable id (stationSurveyScore x) ∧ (∫ y, y ∂stationSurveyScore x) = x := by
  have hp : 0 ≤ (1 + x) / 2 := by linarith only [(abs_le.mp hx).1]
  have hn : 0 ≤ (1 - x) / 2 := by linarith only [(abs_le.mp hx).2]
  have hi (a : ℝ) (w : ℝ) : Integrable (fun y : ℝ => y) (ENNReal.ofReal w • Measure.dirac a) :=
    (integrable_dirac (f := fun y : ℝ => y) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  refine ⟨⟨?_⟩, (hi 1 _).add_measure (hi (-1) _), ?_⟩
  · have hSum : (1 + x) / 2 + (1 - x) / 2 = 1 := by ring
    simp only [stationSurveyScore, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp hn, hSum, ENNReal.ofReal_one]
  · rw [stationSurveyScore, integral_add_measure (hi 1 _) (hi (-1) _),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hn]
    change (1 + x) / 2 * 1 + (1 - x) / 2 * (-1) = x
    ring

end QG.Scalar.Measurements.Stations
