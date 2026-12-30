import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

/-! Laboratory additive readings and their centres after the moving displacement. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

/-- The coefficient of the comoving number observable divided by L². -/
def newtonPulledWeight (L r : ℝ) (w : Space3 → ℝ) (k : Space3) : ℝ :=
  L^2 * (w (L⁻¹ • k) / r)

/-- The classical reading of the same one-particle multiplier as in the trial. -/
def newtonReading (f : Amp) (L r : ℝ) (w : Space3 → ℝ) : ℝ :=
  (pairAmp f (weightAmp (newtonPulledWeight L r w) f)).re

/-- The lab readings per dyadic scale, before applying any smooth factors. -/
def newtonReadings {ι : Type} (r : ℝ) (w : ι → Space3 → ℝ) {n : ℕ} (k : Shell n) (i : ι) : ℝ :=
  (∑ j, w i (k j)) / r

theorem newton_reading_nonneg (f : Amp) (L : ℝ) {r : ℝ} (hr : 0 < r)
    {w : Space3 → ℝ} (hw : ∀ k, 0 ≤ w k) : 0 ≤ newtonReading f L r w := by
  rw [newtonReading, window_weight_pair]
  exact integral_nonneg fun k => mul_nonneg
    (mul_nonneg (sq_nonneg _) (div_nonneg (hw _) hr.le))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem newton_pulled_weight {c : Constants} {L r κ : ℝ} (hL : 0 < L) (hr : 0 < r)
    {w : Space3 → ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    Measurable (newtonPulledWeight L r w) ∧
    (∀ k, |newtonPulledWeight L r w k| ≤ L / r * κ * (c.hbar * ‖k‖)) ∧
    ∀ {n : ℕ} (k : Shell n),
      (∑ j, newtonPulledWeight L r w (L • k j)) / L^2 = (∑ j, w (k j)) / r := by
  refine ⟨?_,fun k => ?_, fun {n} k => ?_⟩
  · unfold newtonPulledWeight
    fun_prop
  · rw [newtonPulledWeight, abs_mul, abs_of_nonneg (sq_nonneg L), abs_div, abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hW _) hr.le)
      (sq_nonneg L)).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le]
    field_simp
  · simp only [newtonPulledWeight, inv_smul_smul₀ hL.ne', ← Finset.mul_sum, ← Finset.sum_div]
    field_simp

end QG.Scalar.Fields
