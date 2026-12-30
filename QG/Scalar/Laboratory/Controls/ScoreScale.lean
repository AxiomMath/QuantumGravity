import QG.Scalar.Laboratory.Controls.ScoreModes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The physical dyadic scale resolves the carrier and its logarithmic budgets. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel

theorem physicalS_pos_score (j : ℕ) : 0 < physicalS j := by
  unfold physicalS
  positivity

theorem one_le_carrier (j : ℕ) : 1 ≤ carrier j := by
  have hs : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold carrier
  exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)

theorem log_physicalS (j : ℕ) : Real.log (physicalS j) = (j : ℝ) * Real.log 2 := by
  rw [physicalS, Real.log_pow]

/-- Every nonnegative fixed carrier power whose growth exponent is smaller
than the required logarithmic exponent tends to zero after division. -/
theorem carrier_log_ratio_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : a / 500 < b) :
    Tendsto (fun j : ℕ => carrier j ^ a / (Real.log (physicalS j)) ^ b) atTop (𝓝 0) := by
  let A := (2 : ℝ) ^ (a / 500) / (Real.log 2) ^ b
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hlog _)
  have hpow : Tendsto (fun j : ℕ => (j : ℝ) ^ (a / 500 - b)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.2 hb)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun j : ℕ => A * (j : ℝ) ^ (a / 500 - b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul A
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    rw [log_physicalS]
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_carrier j)) _)
      (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog.le) _)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with j hj
    have hj₂ : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hj₀ : (0 : ℝ) < j := by linarith
    have hroot : Real.sqrt 2 ≤ (2 : ℝ) := by
      exact (Real.sqrt_le_iff).2 (by constructor <;> norm_num)
    have hupper : (j : ℝ) + Real.sqrt 2 ≤ 2 * j := by linarith
    have hpos : 0 < (j : ℝ) + Real.sqrt 2 := by positivity
    have hl : 0 < ((j : ℝ) * Real.log 2) ^ b := Real.rpow_pos_of_pos (mul_pos hj₀ hlog) _
    rw [log_physicalS, carrier, ← Real.rpow_mul hpos.le,
      show (1 / 500 : ℝ) * a = a / 500 by ring]
    calc
      _ ≤ (2 * (j : ℝ)) ^ (a / 500) / ((j : ℝ) * Real.log 2) ^ b :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hpos.le hupper (by positivity)) hl.le
      _ = A * (j : ℝ) ^ (a / 500 - b) := by
        rw [Real.mul_rpow (by norm_num) hj₀.le, Real.mul_rpow hj₀.le hlog.le,
          Real.rpow_sub hj₀]
        unfold A
        ring

/-- The actual carrier slope lies in the original two-scale range. -/
theorem eventually_carrierSlope :
    ∀ᶠ j : ℕ in atTop, physicalS j ≤ physicalS j * carrier j ∧
      physicalS j * carrier j ≤ physicalS j * Real.log (physicalS j) ^ (1/20 : ℝ) := by
  have ht := (carrier_log_ratio_tendsto (show (0 : ℝ) ≤ 1 by norm_num)
    (show (1 : ℝ) / 500 < 1/20 by norm_num)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with j h jpos
  have hlog : 0 < Real.log (physicalS j) := by
    rw [log_physicalS]
    exact mul_pos (Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp jpos |> Nat.pos_of_ne_zero))
      (Real.log_pos (by norm_num))
  have hC : carrier j ≤ Real.log (physicalS j) ^ (1/20 : ℝ) := by
    rw [Real.rpow_one] at h
    exact (div_lt_one (Real.rpow_pos_of_pos hlog _)).mp h |>.le
  exact ⟨le_mul_of_one_le_right (physicalS_pos_score j).le (one_le_carrier j),
    mul_le_mul_of_nonneg_left hC (physicalS_pos_score j).le⟩

end QG.Scalar.Laboratory
