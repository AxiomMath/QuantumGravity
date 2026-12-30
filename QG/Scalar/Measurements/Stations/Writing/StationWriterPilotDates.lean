import QG.Scalar.Measurements.Survey.Rim.PilotChosenScheduleBands
import QG.Scalar.Measurements.Stations.Readout.StationReservedScale

/-! The simultaneous physical writer stops before the common six-arm registration. -/

noncomputable section

open Filter
namespace QG.Scalar.Measurements.Stations

open ScalarModel.Shares
open ScalarModel.Stations (frequency gridScale)

set_option autoImplicit false

variable {b : ℝ}

private theorem stationWriter_rowBound {N : ℕ} (k : Scale N) {C : ℝ}
    (hb : 0 < b) (hC : 0 < C) (hn : 0 < N) (h : Adequate k C) :
    stationWriterWidth k b ≤ b*C/(5*(N:ℝ)^2) := by
  have hs : 0 < (k.s:ℝ) := Nat.cast_pos.mpr k.usable.1
  have hr : 0 < (k.rows:ℝ) := Nat.cast_pos.mpr k.usable.2.2.1
  have hc : (1:ℝ) ≤ k.cols := by exact_mod_cast k.usable.2.2.2
  have hc' : 0 < (k.cols:ℝ) := zero_lt_one.trans_le hc
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hl : (N:ℝ) ≤ C*k.rows*k.cols := by
    have h₁ := (div_le_iff₀ hC).mp h.1
    rw [mul_comm] at h₁
    exact h₁.trans (le_mul_of_one_le_right (by positivity) hc)
  simp only [stationWriterWidth,Scale.m,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [hl]

/-- The scale depends on the cap and can be selected after the coefficients.
Only the lower row density from adequacy is used. -/
theorem stationWriter_before_ready (hb : 0 < b) {C : ℝ} (hC : 0 < C)
    (κ : Fin 6 → ℝ) (hκ : 0 < κ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ k : Scale N, Adequate k C →
      0 < stationWriterWidth k b/2 ∧ 3*(stationWriterWidth k b/2) ≤ pilotChosenShortUnit κ N 0 := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg := (tendsto_rpow_atTop (show (0:ℝ) < 11/12 by norm_num)).comp hn
  filter_upwards [hn.eventually_gt_atTop (0:ℝ), hg.eventually_ge_atTop (b*C*κ 0)] with N hN hG
  intro k hk
  have hN' := Nat.cast_pos.mp hN
  have hpow : (N:ℝ)^2 * gridScale N = frequency N 0 * (N:ℝ)^(11/12:ℝ) := by
    simp only [frequency, gridScale, Fin.val_zero, show (0:ℕ) < 2 by decide, ↓reduceIte]
    rw [← Real.rpow_natCast,← Real.rpow_add hN,← Real.rpow_add hN]
    norm_num
  have hf : 0 < frequency N 0 := by
    simp only [frequency, Fin.val_zero, show (0:ℕ) < 2 by decide, ↓reduceIte]
    positivity
  have h₀ : b*C/((N:ℝ)^2) ≤ pilotChosenShortUnit κ N 0 := by
    unfold pilotChosenShortUnit
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (gridScale N),hpow]
    change b*C*κ 0 ≤ (N:ℝ)^(11/12:ℝ) at hG
    exact (show b*C*(κ 0*frequency N 0) = frequency N 0*(b*C*κ 0) by ring).trans_le
      (mul_le_mul_of_nonneg_left hG hf.le)
  refine ⟨half_pos (stationWriterWidth_pos k hb hN'),le_trans ?_ h₀⟩
  have hw := stationWriter_rowBound k hb hC hN' hk
  rw [show b*C/(5*(N:ℝ)^2) = b*C/((N:ℝ)^2)/5 by ring] at hw
  linarith only [hw,stationWriterWidth_pos k hb hN']

end QG.Scalar.Measurements.Stations
