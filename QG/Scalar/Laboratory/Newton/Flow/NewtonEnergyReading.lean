import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy

/-! The laboratory reading represented in energy-normalized amplitudes. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields

open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

/-- The laboratory weight divided by the energy density of one mode. -/
def newtonEnergyReadingSymbol (c : Constants) (L r : ℝ) (w : Space3 → ℝ) (k : Space3) : ℝ :=
  newtonPulledWeight L r w k / (c.hbar * ‖k‖)

theorem newtonEnergyReadingSymbol_measurable {L r : ℝ} (c : Constants)
    {w : Space3 → ℝ} (hw : Measurable w) :
    Measurable (newtonEnergyReadingSymbol c L r w) := by
  unfold newtonEnergyReadingSymbol newtonPulledWeight
  fun_prop

theorem newtonEnergyReadingSymbol_bound {c : Constants} {L r κ : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) {w : Space3 → ℝ} (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) (k : Space3) :
    |newtonEnergyReadingSymbol c L r w k| ≤ L / r * κ := by
  have h := (newton_pulled_weight (c := c) hL hr hw hW).2.1 k
  by_cases hk : k = 0
  · simpa [newtonEnergyReadingSymbol, hk] using mul_nonneg (div_nonneg hL.le hr.le) hκ
  · have hp := mul_pos c.quantum (norm_pos_iff.mpr hk)
    rw [newtonEnergyReadingSymbol, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact h

theorem newtonEnergyReading_physical {c : Constants} {L r κ : ℝ}
    (hL : 0 < L) (hr : 0 < r) {w : Space3 → ℝ} (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) (f : Amp) :
    (pairAmp (toEnergy c f)
      (weightAmp (newtonEnergyReadingSymbol c L r w) (toEnergy c f))).re =
      newtonReading f L r w := by
  rw [newtonReading, window_weight_pair, window_weight_pair]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  dsimp only
  have hd : ScalarModel.sq (toEnergy c f) k = c.hbar * ‖k‖ * ScalarModel.sq f k := by
    simp only [toEnergy, weightedAmp, ScalarModel.sq, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)), Finset.mul_sum]
  rw [hd, newtonEnergyReadingSymbol, ← mul_assoc]
  by_cases hk : k = 0
  · have h := (newton_pulled_weight (c := c) hL hr hw hW).2.1 k
    have hz : newtonPulledWeight L r w k = 0 := abs_nonpos_iff.mp (by simpa [hk] using h)
    rw [hz]
    simp
  · rw [div_mul_cancel₀ _ (mul_pos c.quantum (norm_pos_iff.mpr hk)).ne']

end QG.Scalar.Laboratory
