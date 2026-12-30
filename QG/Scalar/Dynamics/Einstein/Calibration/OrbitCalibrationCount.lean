import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBank

/-! The ratio bounds place the calibration bank in a short interval of
dyadic exponents. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel (Constants subpower)
open Canonical.RadialDelay (Windows)
open Scattering.ParticleCalibration (Calibration Table)

set_option autoImplicit false

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}

theorem orbit_calibration_card (cal : Calibration c W start D first F) (i : ℕ)
    {l : ℝ} (hl : 1 ≤ l) : (orbitCalibrationBank W first i l).card ≤ 1 + 68 * W.stage (l^2) := by
  let bank := orbitCalibrationBank W first i l
  let J := W.stage (l^2)
  let K := (2:ℝ)^(J * 34)
  have hJ : (J:ℝ) ≤ (2:ℝ)^J := by
    exact_mod_cast (show J < 2^J from Nat.lt_two_pow_self).le
  have hBounds (d : ℕ) (hd : d ∈ bank) : (2:ℝ)^d ≤ l*K ∧ l ≤ (2:ℝ)^d*K := by
    obtain ⟨hFirst, _, hRange⟩ := (orbitCalibrationBank.mem cal).mp hd
    have hLate := cal.late d hFirst
    let j : ℝ := W.stage ((2:ℝ)^d)
    have hj : 0 < j := by
      change 0 < (W.stage ((2:ℝ)^d) : ℝ)
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hLate.stage)
    have hjJ : j ≤ (J:ℝ) := by
      change (W.stage ((2:ℝ)^d) : ℝ) ≤ (W.stage (l^2) : ℝ)
      exact_mod_cast W.increasing (hRange.bounds hLate).1
    have hPower : j^34 ≤ K := by
      change j^34 ≤ (2:ℝ)^(J * 34)
      rw [pow_mul]
      exact pow_le_pow_left₀ hj.le (hjJ.trans hJ) 34
    have hr : 0 < (2:ℝ)^d := by positivity
    obtain ⟨hLower, hUpper⟩ := hRange
    have hLower' : 1 / j^34 ≤ l / (2:ℝ)^d := by simpa only [one_div] using hLower
    have hRadius : (2:ℝ)^d ≤ l * j^34 := by
      simpa only [one_mul] using (div_le_div_iff₀ (pow_pos hj 34) hr).mp hLower'
    exact ⟨hRadius.trans (mul_le_mul_of_nonneg_left hPower (zero_le_one.trans hl)),
      ((div_le_iff₀ hr).mp hUpper).trans (by
        rw [mul_comm ((2:ℝ)^d) K]
        exact mul_le_mul_of_nonneg_right hPower hr.le)⟩
  change bank.card ≤ 1 + 68 * J
  by_cases hBank : bank.Nonempty
  · let d₀ := bank.min' hBank
    have hd₀ := (hBounds d₀ (bank.min'_mem hBank)).2
    have hSubset : bank ⊆ Finset.Icc d₀ (d₀ + 68 * J) := by
      intro d hd
      refine Finset.mem_Icc.mpr ⟨bank.min'_le d hd, ?_⟩
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      calc
        (2:ℝ)^d ≤ l*K := (hBounds d hd).1
        _ ≤ ((2:ℝ)^d₀*K)*K := mul_le_mul_of_nonneg_right hd₀ (by dsimp [K]; positivity)
        _ = (2:ℝ)^(d₀ + 68 * J) := by
          dsimp only [K]
          rw [← pow_add, ← pow_add]
          congr 1
          omega
    have hCard := Finset.card_le_card hSubset
    rw [Nat.card_Icc] at hCard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBank]
    simp

theorem orbit_calibration_count (cal : Calibration c W start D first F) (i : ℕ)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hStage : subpower atTop (Real.log ∘ L) (fun n => (W.stage (L n ^ 2) : ℝ)) 0) :
    subpower atTop (Real.log ∘ L) (fun n => ((orbitCalibrationBank W first i (L n)).card:ℝ)) 0 := by
  intro ε hε
  have hHalf := half_pos hε
  have hLog := Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_ge_atTop 1, hStage (ε/2) hHalf,
    ((tendsto_rpow_atTop hHalf).comp hLog).eventually_ge_atTop (69:ℝ)] with n hn hStageN hGrow
  simp only [Function.comp_apply, zero_add, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hStageN ⊢
  let s := Real.log (L n)
  change (69:ℝ) ≤ s^(ε/2) at hGrow
  have hs : 0 ≤ s := Real.log_nonneg hn
  calc
    _ ≤ 1 + 68 * (W.stage (L n ^ 2) : ℝ) := by exact_mod_cast orbit_calibration_card cal i hn
    _ ≤ 69 * s^(ε/2) := by linarith only [hStageN, hGrow]
    _ ≤ s^(ε/2) * s^(ε/2) := mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hs _)
    _ = s^ε := by rw [← Real.rpow_add_of_nonneg hs hHalf.le hHalf.le, add_halves]

end QG.Scalar.Dynamics.Einstein
