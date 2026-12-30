import QG.Scalar.Measurements.Survey.Estimation.StationSurveyFailure

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationSurveyClip (K y : ℝ) := max K⁻¹ (min K y)

theorem stationSurveyClip_rms {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    {g : Ω → ℝ} (hg : Measurable g) {K x u : ℝ} (hK : 0 < K)
    (hx : x ∈ Set.Icc K⁻¹ K) (hu : 0 ≤ u)
    (good : ∀ ω ∈ E, |g ω - x| ≤ u) (bad : μ.real Eᶜ * K^2 ≤ u^2) :
    let f := fun ω => stationSurveyClip K (g ω)
    Measurable f ∧ (∀ ω, f ω ∈ Set.Icc K⁻¹ K) ∧ (∀ ω ∈ E, |f ω - x| ≤ u) ∧
    Integrable (fun ω => (f ω - x)^2) μ ∧ Real.sqrt (∫ ω, (f ω - x)^2 ∂μ) ≤ 2*u := by
  let f := fun ω => stationSurveyClip K (g ω)
  have hf : Measurable f := measurable_const.max (measurable_const.min hg)
  have hRange (ω : Ω) : f ω ∈ Set.Icc K⁻¹ K :=
    ⟨le_max_left _ _, max_le (hx.1.trans hx.2) (min_le_left _ _)⟩
  have hGood (ω : Ω) (hω : ω ∈ E) : |f ω - x| ≤ u := by
    have hMin : |min K (g ω) - x| ≤ u := by
      have h := abs_min_sub_min_le_max K (g ω) K x
      rw [min_eq_right hx.2, sub_self, abs_zero] at h
      exact h.trans (max_le hu (good ω hω))
    have h := abs_max_sub_max_le_max K⁻¹ (min K (g ω)) K⁻¹ x
    rw [max_eq_right hx.1, sub_self, abs_zero] at h
    exact h.trans (max_le hu hMin)
  have hFloor : 0 ≤ K⁻¹ := inv_nonneg.mpr hK.le
  have hBound (ω : Ω) : |f ω - x| ≤ K :=
    abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (hFloor.trans hx.1)).trans (hRange ω).2,
        (sub_le_self _ (hFloor.trans (hRange ω).1)).trans hx.2⟩
  refine ⟨hf, hRange, hGood, ?_⟩
  have hAbs : Measurable (fun ω => |f ω - x|) :=
    continuous_abs.measurable.comp (hf.sub measurable_const)
  have h := stationSurveyFailure (C := 1) hE hAbs
    (fun ω => abs_nonneg (f ω - x)) hu zero_le_one hK.le hBound
    (fun ω hω => by simpa only [one_mul] using hGood ω hω) bad
  simpa only [sq_abs, show (1 : ℝ) + 1 = 2 by norm_num] using h

end QG.Scalar.Measurements.Stations
