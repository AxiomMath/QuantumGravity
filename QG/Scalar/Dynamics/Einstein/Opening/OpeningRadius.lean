import QG.Canonical.RadialDelay
import QG.ScalarModel.Processes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The opening radius on the installed radial windows. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel

set_option autoImplicit false

def openingRadius (W : Canonical.RadialDelay.Windows) (ρ L : ℝ) : ℝ :=
  ρ / Real.sqrt (1 + (W.stage (L ^ 5) : ℝ))

theorem opening_radius_pos (W : Canonical.RadialDelay.Windows) {ρ : ℝ}
    (hρ : 0 < ρ) (L : ℝ) : 0 < openingRadius W ρ L := by
  unfold openingRadius
  exact div_pos hρ (Real.sqrt_pos.2 (by positivity))

/-- The reciprocal radius grows more slowly than every positive power
along a sequence of scales tending to infinity. -/
theorem opening_radius_slow (W : Canonical.RadialDelay.Windows) {ρ : ℝ} (hρ : 0 < ρ)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    subpower atTop L (fun n => (openingRadius W ρ (L n))⁻¹) 0 := by
  intro ε hε
  have hPow : Tendsto (fun t : ℝ => t ^ 5) atTop atTop :=
    tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)
  have hLog := (isLittleO_log_rpow_atTop hε).bound (show 0 < ρ / 10 by positivity)
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), (hPow.comp hL).eventually W.slow,
    hL.eventually hLog, ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop
      (2 * (2 + Real.log 2) / ρ)] with n hn hStage hLog hLarge
  have hL₀ : 0 < L n := zero_lt_one.trans_le hn
  have hLogL : Real.log (L n) ≤ (ρ / 10) * (L n) ^ ε := by
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL₀.le _)] using hLog)
  have hLogBound : Real.log (1 + (L n) ^ 5) ≤ Real.log 2 + 5 * Real.log (L n) := by
    have h := Real.log_le_log (by positivity : 0 < 1 + (L n) ^ 5)
      (show 1 + (L n) ^ 5 ≤ 2 * (L n) ^ 5 by linarith [one_le_pow₀ (n := 5) hn])
    rwa [Real.log_mul (by norm_num) (pow_ne_zero 5 hL₀.ne'), Real.log_pow, Nat.cast_ofNat] at h
  have hConstant : 2 * (2 + Real.log 2) ≤ (L n) ^ ε * ρ := (div_le_iff₀ hρ).mp hLarge
  let d : ℝ := 1 + (W.stage ((L n) ^ 5) : ℝ)
  have hd : 1 ≤ d := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hDen : d ≤ (L n) ^ ε * ρ := by
    change (W.stage ((L n) ^ 5) : ℝ) ≤ 1 + Real.log (1 + (L n) ^ 5) at hStage
    dsimp only [d]
    linarith only [hStage, hLogBound, hLogL, hConstant]
  rw [abs_of_pos (inv_pos.mpr (opening_radius_pos W hρ (L n))), zero_add]
  change (ρ / Real.sqrt d)⁻¹ ≤ (L n) ^ ε
  rw [inv_div, div_le_iff₀ hρ]
  exact (Real.sqrt_le_self_iff.mpr (Or.inr hd)).trans hDen

end QG.Scalar.Dynamics.Einstein
