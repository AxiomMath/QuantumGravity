import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

/-! Half-open radial band projections and their norm bounds. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private openingIndicator openingIndicatorValue_ae
  from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

private theorem stationWardBand_measurable (a b : ℝ) :
    MeasurableSet {p : Space3 | 1+‖p‖ ∈ Ico a b} :=
  measurableSet_Ico.preimage (measurable_const.add measurable_norm)

def stationWardBand (a b : ℝ) : RealFrameAmbient →L[ℂ] RealFrameAmbient :=
  openingIndicator (stationWardBand_measurable a b)

theorem stationWardBand_apply (a b : ℝ) (f : RealFrameAmbient) :
    ⇑(stationWardBand a b f) =ᵐ[volume]
      {p : Space3 | 1+‖p‖ ∈ Ico a b}.indicator f :=
  openingIndicatorValue_ae (stationWardBand_measurable a b) f

theorem stationWardBand_bound {a b K : ℝ} (hK : 0 ≤ K) {f g : RealFrameAmbient}
    (h : ∀ᵐ p ∂(volume : Measure Space3), 1+‖p‖ ∈ Ico a b → ‖f p‖ ≤ K * ‖g p‖) :
    ‖stationWardBand a b f‖ ≤ K * ‖g‖ := by
  calc
    _ ≤ ‖(K : ℂ) • g‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [stationWardBand_apply a b f, Lp.coeFn_smul (K : ℂ) g, h] with p hf hg hp
      rw [hf, hg, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hK]
      by_cases hp' : p ∈ {q : Space3 | 1+‖q‖ ∈ Ico a b}
      · rw [indicator_of_mem hp']
        exact hp hp'
      · rw [indicator_of_notMem hp', norm_zero]
        exact mul_nonneg hK (norm_nonneg _)
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK]

theorem stationWardBand_tail {a b c d : ℝ} (ha : a ≤ c) (hb : d ≤ b)
    {f g : RealFrameAmbient} (h : ∀ᵐ p ∂(volume : Measure Space3), ‖f p‖ ≤ ‖g p‖) :
    ‖f - stationWardBand a b f‖ ≤ ‖g - stationWardBand c d g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub f (stationWardBand a b f), Lp.coeFn_sub g (stationWardBand c d g),
    stationWardBand_apply a b f, stationWardBand_apply c d g, h] with p hf hg hF hG hp
  simp only [hf, hg, Pi.sub_apply, hF, hG]
  by_cases hpA : p ∈ {q : Space3 | 1+‖q‖ ∈ Ico a b}
  · rw [indicator_of_mem hpA, sub_self, norm_zero]
    exact norm_nonneg _
  · have hpC : p ∉ {q : Space3 | 1+‖q‖ ∈ Ico c d} :=
      fun hq => hpA ⟨ha.trans hq.1, hq.2.trans_le hb⟩
    simpa only [indicator_of_notMem hpA, indicator_of_notMem hpC, sub_zero] using hp

end QG.Scalar.Measurements.Stations
